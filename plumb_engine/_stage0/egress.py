"""Private-group zero-egress boundary enforcement for Plumb Stage-0.

Blocks any artifact marked `PRIVATE_GROUP` from leaving the local sandbox to an external
classifier or public boundary unless a valid Ed25519-signed group-scoped approval exists.
"""
from __future__ import annotations

from .watchlists import *  # noqa: F401,F403

def enforce_private_group_egress(
    disclosure: Dict[str, Any],
    *,
    requested_endpoint: Optional[str] = None,
    transition_to_public: bool = False,
    verified_owner_release: bool = False,
    group_public_keys: Optional[Dict[str, Any]] = None,
    group_key_bindings: Optional[Dict[str, str]] = None,
    required_group_ids: Optional[Sequence[str]] = None,
) -> None:
    """Enforce Master Prompt §5.6 & Evidence Envelopes §2.3 private-group isolation (Ed25519 verified,
    per-group key-bound, and multi-group consensus enforced — closes Pass v16 S3-N1b & S3-N2!)."""
    policy = disclosure["privacy_and_egress_policy"]
    state = disclosure["state"]

    if state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") and not verified_owner_release:
        raise VerificationError(
            ERR_HOLD_CONFLICT,
            f"Target {disclosure['target_object_id']} is in {state}; export/release blocked fail-closed",
        )

    is_private = (
        state == "PRIVATE_GROUP"
        or bool(str(policy.get("private_group_id") or "").strip())
        or bool(required_group_ids)
    )

    if requested_endpoint is not None and is_private:
        if policy["external_classifier_egress"] == "FORBIDDEN":
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                f"External classifier/model egress to {requested_endpoint!r} is FORBIDDEN in PRIVATE_GROUP {policy['private_group_id']}",
            )
        if not policy.get("egress_grant_id") or requested_endpoint not in policy.get("allowed_model_endpoints", []):
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                f"Endpoint {requested_endpoint!r} not authorized by scoped egress_grant_id for PRIVATE_GROUP {policy['private_group_id']}",
            )

    if transition_to_public and is_private:
        preview_sha = policy.get("public_boundary_preview_sha256")
        sigs = policy.get("group_approval_signatures") or []
        if not preview_sha or not sigs or not group_public_keys:
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                "PRIVATE_GROUP -> PUBLIC transition requires Ed25519-verified group_approval_signatures over public_boundary_preview_sha256",
            )
        raw_pgid = str(policy.get("private_group_id") or "").strip()
        if required_group_ids is not None:
            req_groups = sorted({g.strip() for raw_g in required_group_ids for g in str(raw_g).split("+") if g.strip()})
        else:
            req_groups = sorted({g.strip() for g in raw_pgid.split("+") if g.strip()})
        if not req_groups:
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                "PRIVATE_GROUP -> PUBLIC transition blocked: missing required private_group_id",
            )
        if not isinstance(preview_sha, str) or len(preview_sha) != 64 or any(c not in "0123456789abcdef" for c in preview_sha.lower()):
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                f"PRIVATE_GROUP -> PUBLIC transition requires valid 64-hex SHA-256 public_boundary_preview_sha256 (got {preview_sha!r})",
            )
        msg_full = jcs_canonical_bytes(
            {
                "target_object_id": disclosure["target_object_id"],
                "private_group_id": policy["private_group_id"],
                "public_boundary_preview_sha256": preview_sha,
            }
        )

        def _bound_msg(kid_b: str, pgid_b: Any) -> bytes:
            return jcs_canonical_bytes(
                {
                    "domain": "OPENCLOSE_GROUP_APPROVAL_V2",
                    "algorithm": "Ed25519",
                    "canonicalization": "RFC8785-JCS",
                    "key_id": kid_b,
                    "target_object_id": disclosure["target_object_id"],
                    "private_group_id": pgid_b,
                    "public_boundary_preview_sha256": preview_sha,
                }
            )

        def _lookup_bound_group_key(kid: str, gid: str) -> Optional[bytes]:
            if not isinstance(group_public_keys, dict):
                return None
            # Form 1: Nested per-group map `{group_id: {key_id: bytes}}`
            nested = group_public_keys.get(gid)
            if isinstance(nested, dict):
                pk_n = nested.get(kid)
                return pk_n if isinstance(pk_n, (bytes, bytearray)) else None
            # Form 2: Flat `{key_id: bytes}` — MUST be cryptographically bound to `gid` via `group_key_bindings`
            # OR an unambiguous single-group prefix (`gid`, `gid:<id>`, `gid/<id>`). Suffix matching (`:<gid>`)
            # is FORBIDDEN because `grp-A:grp-B` would ambiguously satisfy BOTH `grp-A` and `grp-B` (Pass v17 S3-!
            pk_f = group_public_keys.get(kid)
            if not isinstance(pk_f, (bytes, bytearray)):
                return None
            # Never allow an explicit `<prefix>:` or `<prefix>/` namespace on `kid` to be overridden to a different `gid`!
            if ":" in kid and kid.split(":", 1)[0] != gid:
                return None
            if "/" in kid and kid.split("/", 1)[0] != gid:
                return None
            if group_key_bindings:
                return bytes(pk_f) if group_key_bindings.get(kid) == gid else None
            if kid == gid or kid.startswith(f"{gid}:") or kid.startswith(f"{gid}/"):
                return bytes(pk_f)
            return None

        missing_groups: List[str] = []
        used_kids: set[str] = set()
        used_pks: set[bytes] = set()
        for gid in req_groups:
            msg_gid = jcs_canonical_bytes(
                {
                    "target_object_id": disclosure["target_object_id"],
                    "private_group_id": gid,
                    "public_boundary_preview_sha256": preview_sha,
                }
            )
            gid_verified = False
            for item in sigs:
                if ":" not in item:
                    continue
                kid, sig_hex = item.rsplit(":", 1)
                if kid in used_kids:
                    continue
                pk = _lookup_bound_group_key(kid, gid)
                if pk is None or pk in used_pks:
                    continue
                try:
                    sig_b = bytes.fromhex(sig_hex)
                except ValueError:
                    continue
                if (
                    ed25519_verify(pk, _bound_msg(kid, policy["private_group_id"]), sig_b)
                    or (len(req_groups) > 1 and ed25519_verify(pk, _bound_msg(kid, gid), sig_b))
                    or ed25519_verify(pk, msg_full, sig_b)
                    or (len(req_groups) > 1 and ed25519_verify(pk, msg_gid, sig_b))
                ):
                    gid_verified = True
                    used_kids.add(kid)
                    used_pks.add(pk)
                    break
            if not gid_verified:
                missing_groups.append(gid)
        if missing_groups:
            raise VerificationError(
                ERR_PRIVATE_EGRESS_BLOCKED,
                f"PRIVATE_GROUP -> PUBLIC transition blocked: missing valid group-bound Ed25519 approval signature(s) for group(s) {missing_groups}",
            )
