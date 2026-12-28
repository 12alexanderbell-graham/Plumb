"""JSON Schema Draft 2020-12 loader and validator for all Plumb objects.

Loads schemas from `schemas/` and validates every record and receipt before persistence or signing, rejecting unknown or self-attested fields fail-closed.
"""
from __future__ import annotations

import json
import math
import re
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional

from jsonschema import Draft202012Validator, FormatChecker
from referencing import Registry, Resource
from referencing.jsonschema import DRAFT202012

from plumb_engine.errors import (
    ERR_SCHEMA_VALIDATION,
    ERR_SELF_ATTESTED_VERDICT,
    VerificationError,
)

SCHEMAS_DIR = Path(__file__).resolve().parents[1] / "schemas"

# Fields that an author payload (CheckedArtifact / domain_input) MUST NEVER self-attest.
FORBIDDEN_SELF_ATTESTATION_KEYS = frozenset({
    "receipt_id",
    "receipt_ids",
    "execution_receipt",
    "execution_receipts",
    "safety_triage",
    "safety_triage_receipt",
    "safety_triage_receipt_ids",
    "disclosure_status",
    "verdict",
    "verified",
    "is_verified",
    "passed",
    "epistemic_ceiling",
    "claim_epistemic_ceiling",
    "zero_sorry",
    "axioms_clean",
    "non_vacuous",
    "watchlist_clear",
    "biosecurity_clear",
    "leakage_free",
    "dimensional_ok",
    "stoichiometry_ok",
    "signature",
    "sig_hex",
})


def _make_format_checker() -> FormatChecker:
    fc = FormatChecker()

    @fc.checks("date-time")
    def _chk_dt(val: object) -> bool:
        if not isinstance(val, str):
            return True
        try:
            datetime.fromisoformat(val.replace("Z", "+00:00"))
            return ("T" in val or " " in val) and ("\n" not in val)
        except ValueError:
            return False

    @fc.checks("uri")
    def _chk_uri(val: object) -> bool:
        if not isinstance(val, str):
            return True
        return bool(re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*://\S+\Z", val))

    return fc


def _anchor_end_patterns(node: Any) -> Any:
    """Ensure every JSON Schema regex ending in `$` uses Python `\\Z` so trailing `\\n` cannot bypass."""
    if isinstance(node, dict):
        out: Dict[str, Any] = {}
        for k, v in node.items():
            if k == "pattern" and isinstance(v, str) and v.endswith("$") and not v.endswith(r"\$"):
                out[k] = v[:-1] + r"\Z"
            else:
                out[k] = _anchor_end_patterns(v)
        return out
    if isinstance(node, list):
        return [_anchor_end_patterns(x) for x in node]
    return node


def _check_finite_numbers(obj: Any, path: str = "$") -> List[str]:
    errs: List[str] = []
    if isinstance(obj, float) and not math.isfinite(obj):
        errs.append(f"{path}: non-finite float {obj!r} forbidden in JSON Schema / RFC 8785")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            errs.extend(_check_finite_numbers(v, f"{path}.{k}"))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            errs.extend(_check_finite_numbers(item, f"{path}[{idx}]"))
    return errs


class SchemaRegistry:
    """Loads all OpenClose JSON Schema 2020-12 files into a real `referencing.Registry`
    with compiled `jsonschema.Draft202012Validator` instances."""

    def __init__(self, schemas_dir: Path = SCHEMAS_DIR) -> None:
        self.schemas_dir = Path(schemas_dir)
        self._raw: Dict[str, Dict[str, Any]] = {}
        resources = []
        for p in sorted(self.schemas_dir.glob("*.json")):
            data = _anchor_end_patterns(json.loads(p.read_text(encoding="utf-8")))
            Draft202012Validator.check_schema(data)
            self._raw[p.name] = data
            res = Resource.from_contents(data, default_specification=DRAFT202012)
            resources.append((p.name, res))
            if "$id" in data:
                self._raw[data["$id"]] = data
                resources.append((data["$id"], res))
                # Also map relative filename under the $id base URI
                base_dir = data["$id"].rsplit("/", 1)[0] + "/"
                resources.append((base_dir + p.name, res))
        self._ref_registry: Registry = Registry().with_resources(resources)
        self._format_checker = _make_format_checker()
        self._validators: Dict[str, Draft202012Validator] = {}

    def get(self, name_or_id: str) -> Dict[str, Any]:
        if name_or_id in self._raw:
            return self._raw[name_or_id]
        raise KeyError(f"Unknown OpenClose schema: {name_or_id!r}")

    def validator(self, name_or_id: str) -> Draft202012Validator:
        if name_or_id not in self._validators:
            schema = self.get(name_or_id)
            self._validators[name_or_id] = Draft202012Validator(
                schema=schema,
                registry=self._ref_registry,
                format_checker=self._format_checker,
            )
        return self._validators[name_or_id]


_DEFAULT_REGISTRY: Optional[SchemaRegistry] = None


def get_registry() -> SchemaRegistry:
    global _DEFAULT_REGISTRY
    if _DEFAULT_REGISTRY is None:
        _DEFAULT_REGISTRY = SchemaRegistry()
    return _DEFAULT_REGISTRY


def detect_self_attestation(payload: Any, path: str = "$") -> List[str]:
    """Scan an author-submitted CheckedArtifact payload for forbidden verifier/verdict keys."""
    hits: List[str] = []
    if isinstance(payload, dict):
        for k, v in payload.items():
            if k in FORBIDDEN_SELF_ATTESTATION_KEYS:
                hits.append(f"{path}.{k}")
            hits.extend(detect_self_attestation(v, f"{path}.{k}"))
    elif isinstance(payload, list):
        for idx, item in enumerate(payload):
            hits.extend(detect_self_attestation(item, f"{path}[{idx}]"))
    return hits


def validate_object(
    instance: Dict[str, Any],
    schema_name: str,
    *,
    reject_self_attestation: bool = False,
    registry: Optional[SchemaRegistry] = None,
) -> None:
    """Validate `instance` strictly against full Draft 2020-12 `schema_name`."""
    if reject_self_attestation:
        hits = detect_self_attestation(instance)
        if hits:
            raise VerificationError(
                ERR_SELF_ATTESTED_VERDICT,
                f"Author payload attempted to self-attest forbidden verifier fields: {hits}",
                {"forbidden_paths": hits},
            )

    fin_errs = _check_finite_numbers(instance)
    if fin_errs:
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            f"Non-finite numeric values rejected against {schema_name}: {fin_errs[:5]}",
            {"schema": schema_name, "errors": fin_errs[:20]},
        )

    reg = registry or get_registry()
    val = reg.validator(schema_name)
    raw_errs = sorted(val.iter_errors(instance), key=lambda e: [str(p) for p in e.absolute_path])
    if raw_errs:
        formatted = []
        for e in raw_errs[:20]:
            loc = "$" + "".join(f"[{p}]" if isinstance(p, int) else f".{p}" for p in e.absolute_path)
            formatted.append(f"{loc}: {e.message}")
        raise VerificationError(
            ERR_SCHEMA_VALIDATION,
            f"Schema validation failed for {schema_name}: {formatted[:5]}",
            {"schema": schema_name, "errors": formatted},
        )
