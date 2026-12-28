"""Client for the privilege-separated Plumb verification daemon (`plumbd`).

Connects over a kernel-peer-checked `0o600` Unix domain socket (`OPENCLOSE_PLUMBD_SOCK`)
or role-authenticated HTTP (`OPENCLOSE_PLUMBD_URL` + `OPENCLOSE_PLUMBD_TOKEN`), uploading
inline content bundles so untrusted worker processes never touch private Ed25519 keys,
never touch `ledger.sqlite`, and cannot exploit host-path TOCTOU races.
"""

from __future__ import annotations

import base64
import http.client
import json
import os
import socket
import urllib.parse
from pathlib import Path
from typing import Any, Dict, Optional, Sequence


class _UnixHTTPConnection(http.client.HTTPConnection):
    def __init__(self, socket_path: str, timeout: float = 120.0) -> None:
        super().__init__("localhost", timeout=timeout)
        self._socket_path = socket_path

    def connect(self) -> None:
        sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sock.settimeout(self.timeout)
        sock.connect(self._socket_path)
        self.sock = sock


class PlumbDaemonClient:
    """RPC client for `plumbd` over Unix domain socket or Bearer-authenticated HTTP."""

    def __init__(
        self,
        *,
        socket_path: Optional[Path | str] = None,
        base_url: Optional[str] = None,
        auth_token: Optional[str] = None,
        prosecutor_token: Optional[str] = None,
        timeout_s: float = 180.0,
    ) -> None:
        env_sock = os.environ.get("OPENCLOSE_PLUMBD_SOCK", "").strip()
        env_url = os.environ.get("OPENCLOSE_PLUMBD_URL", "").strip()
        env_tok = os.environ.get("OPENCLOSE_PLUMBD_TOKEN", "").strip()
        env_ptok = os.environ.get("OPENCLOSE_PLUMBD_PROSECUTOR_TOKEN", "").strip()

        self.socket_path = str(Path(socket_path).resolve()) if socket_path else (env_sock or "")
        self.base_url = (base_url if base_url is not None else env_url).strip().rstrip("/")
        self.auth_token = (auth_token if auth_token is not None else env_tok).strip()
        self.prosecutor_token = (prosecutor_token if prosecutor_token is not None else env_ptok).strip()
        self.timeout_s = float(timeout_s)

    @property
    def configured(self) -> bool:
        return bool(self.socket_path or self.base_url)

    def _request(
        self,
        method: str,
        path: str,
        body: Optional[Dict[str, Any]] = None,
        *,
        use_prosecutor_token: bool = False,
    ) -> Dict[str, Any]:
        headers: Dict[str, str] = {"Accept": "application/json"}
        payload: Optional[bytes] = None
        if body is not None:
            payload = json.dumps(body, ensure_ascii=False).encode("utf-8")
            headers["Content-Type"] = "application/json"
        if self.auth_token:
            headers["Authorization"] = f"Bearer {self.auth_token}"
        if use_prosecutor_token and self.prosecutor_token:
            headers["X-Plumb-Role-Token"] = self.prosecutor_token

        if self.socket_path:
            conn: http.client.HTTPConnection = _UnixHTTPConnection(self.socket_path, timeout=self.timeout_s)
            req_path = path
        elif self.base_url:
            parsed = urllib.parse.urlparse(self.base_url)
            if parsed.scheme == "https":
                conn = http.client.HTTPSConnection(parsed.hostname or "127.0.0.1", parsed.port or 443, timeout=self.timeout_s)
            else:
                conn = http.client.HTTPConnection(parsed.hostname or "127.0.0.1", parsed.port or 80, timeout=self.timeout_s)
            req_path = f"{parsed.path.rstrip('/')}{path}"
        else:
            raise RuntimeError("PlumbDaemonClient is not configured (set socket_path or base_url)")

        try:
            conn.request(method, req_path, body=payload, headers=headers)
            resp = conn.getresponse()
            raw = resp.read().decode("utf-8", errors="replace")
            data = json.loads(raw) if raw.strip() else {}
            if resp.status >= 400 and "error" not in data:
                data["error"] = f"HTTP {resp.status}"
                data["ok"] = False
            elif resp.status >= 400:
                data["ok"] = False
            return data
        finally:
            conn.close()

    def health(self) -> Dict[str, Any]:
        return self._request("GET", "/v1/health")

    def get_public_keyring(self) -> Dict[str, Any]:
        return self._request("GET", "/v1/keyring.pub")

    def verify_audit_chain(self) -> Dict[str, Any]:
        return self._request("GET", "/v1/audit/verify")

    def export_bundle(self, artifact_id: str) -> Dict[str, Any]:
        q = urllib.parse.urlencode({"artifact_id": str(artifact_id or "")})
        return self._request("GET", f"/v1/export_bundle?{q}")

    def prosecute(
        self,
        *,
        artifact_id: str,
        correspondence_audit: Dict[str, Any],
        novelty_audit: Dict[str, Any],
        require_dual_auditor: bool = False,
    ) -> Dict[str, Any]:
        return self._request(
            "POST",
            "/v1/prosecute",
            {
                "artifact_id": str(artifact_id),
                "require_dual_auditor": bool(require_dual_auditor),
                "correspondence_audit": dict(correspondence_audit),
                "novelty_audit": dict(novelty_audit),
            },
            use_prosecutor_token=True,
        )

    def inspect_lean_target(
        self,
        *,
        artifact_root: Path | str,
        lean_files: Sequence[str],
        targets: Optional[Sequence[str]] = None,
        permitted_custom_axioms: Sequence[str] = (),
    ) -> Dict[str, Any]:
        root_p = Path(artifact_root).resolve()
        inline_files: Dict[str, Any] = {}
        norm_rels = []
        for rel in lean_files:
            clean_rel = str(rel).replace("\\", "/").lstrip("/")
            fp = (root_p / clean_rel).resolve()
            fp.relative_to(root_p)
            inline_files[clean_rel] = {
                "content_b64": base64.b64encode(fp.read_bytes()).decode("ascii"),
                "role": "proof",
            }
            norm_rels.append(clean_rel)
        return self._request(
            "POST",
            "/v1/inspect/lean_target",
            {
                "files": inline_files,
                "lean_files": norm_rels,
                "targets": [str(t) for t in (targets or []) if str(t).strip()],
                "permitted_custom_axioms": [str(a) for a in permitted_custom_axioms if str(a).strip()],
            },
        )

    def verify_domain(
        self,
        *,
        artifact_root: Path | str,
        manifest_files: Sequence[Sequence[str]],
        problem_statement: str,
        envelope_category: str,
        sub_envelope: str,
        epistemic_classes: Sequence[str],
        statement_representation: str,
        closure_role: str,
        domain_input: Dict[str, Any],
        domain_cardinality: Optional[str] = None,
        finite_bound_spec: Optional[Dict[str, Any]] = None,
        assumptions_ledger: Sequence[Dict[str, Any]] = (),
        verified_bridge_ids: Sequence[str] = (),
        prefer_oci: bool = True,
        pinning_mode: Optional[str] = None,
        correspondence_audit: Optional[Dict[str, Any]] = None,
        novelty_audit: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        root_p = Path(artifact_root).resolve()
        inline_files: Dict[str, Any] = {}
        for item in manifest_files:
            rel_raw, role_raw = str(item[0]), str(item[1] if len(item) > 1 else "certificate")
            clean_rel = rel_raw.replace("\\", "/").lstrip("/")
            fp = (root_p / clean_rel).resolve()
            fp.relative_to(root_p)
            inline_files[clean_rel] = {
                "content_b64": base64.b64encode(fp.read_bytes()).decode("ascii"),
                "role": role_raw,
            }
        body: Dict[str, Any] = {
            "files": inline_files,
            "problem_statement": problem_statement,
            "envelope_category": envelope_category,
            "sub_envelope": sub_envelope,
            "epistemic_classes": list(epistemic_classes),
            "statement_representation": statement_representation,
            "closure_role": closure_role,
            "domain_input": dict(domain_input),
            "assumptions_ledger": list(assumptions_ledger),
            "verified_bridge_ids": list(verified_bridge_ids),
            "prefer_oci": bool(prefer_oci),
        }
        if domain_cardinality is not None:
            body["domain_cardinality"] = domain_cardinality
        if finite_bound_spec is not None:
            body["finite_bound_spec"] = finite_bound_spec
        if pinning_mode is not None:
            body["pinning_mode"] = str(pinning_mode)
        if correspondence_audit is not None:
            body["correspondence_audit"] = correspondence_audit
        if novelty_audit is not None:
            body["novelty_audit"] = novelty_audit
        return self._request(
            "POST",
            "/v1/verify/domain",
            body,
            use_prosecutor_token=bool(
                self.prosecutor_token
                and (
                    correspondence_audit
                    or novelty_audit
                    or pinning_mode in ("EXTERNAL_PINNED", "DUAL_FORMALIZED_PINNED")
                )
            ),
        )

    def verify_lean(
        self,
        *,
        artifact_root: Path | str,
        lean_files: Sequence[str],
        target_name: str,
        problem_statement: str = "",
        expected_pp_type: str = "",
        expected_transitive_closure_sha256: Optional[Any] = None,
        closure_role: str = "FULL_TARGET",
        declaration_role: str = "MAIN_CLAIM",
        lean_verification_mode: str = "STRICT_STATIC_SANDBOX",
        allow_airgapped_seatbelt_for_host_lean: bool = False,
        require_exact_target_match: Optional[bool] = None,
        pinning_mode: Optional[str] = None,
        correspondence_audit: Optional[Dict[str, Any]] = None,
        novelty_audit: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """Upload Lean source files inline by content (eliminating host-path TOCTOU) and verify inside `plumbd`."""
        root_p = Path(artifact_root).resolve()
        inline_files: Dict[str, Any] = {}
        norm_rels = []
        for rel in lean_files:
            clean_rel = str(rel).replace("\\", "/").lstrip("/")
            fp = (root_p / clean_rel).resolve()
            fp.relative_to(root_p)
            inline_files[clean_rel] = {
                "content_b64": base64.b64encode(fp.read_bytes()).decode("ascii"),
                "role": "proof",
            }
            norm_rels.append(clean_rel)

        body: Dict[str, Any] = {
            "files": inline_files,
            "lean_files": norm_rels,
            "target_name": target_name,
            "problem_statement": problem_statement or f"Verify {target_name}",
            "expected_pp_type": expected_pp_type,
            "closure_role": closure_role,
            "declaration_role": declaration_role,
            "lean_verification_mode": lean_verification_mode,
            "allow_airgapped_seatbelt_for_host_lean": bool(allow_airgapped_seatbelt_for_host_lean),
        }
        if expected_transitive_closure_sha256 is not None:
            body["expected_transitive_closure_sha256"] = expected_transitive_closure_sha256
        if require_exact_target_match is not None:
            body["require_exact_target_match"] = bool(require_exact_target_match)
        if pinning_mode is not None:
            body["pinning_mode"] = str(pinning_mode)
        if correspondence_audit is not None:
            body["correspondence_audit"] = correspondence_audit
        if novelty_audit is not None:
            body["novelty_audit"] = novelty_audit
        return self._request(
            "POST",
            "/v1/submit/lean_bundle",
            body,
            use_prosecutor_token=bool(
                self.prosecutor_token
                and (
                    correspondence_audit
                    or novelty_audit
                    or pinning_mode in ("EXTERNAL_PINNED", "DUAL_FORMALIZED_PINNED")
                )
            ),
        )
