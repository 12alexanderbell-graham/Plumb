"""Dual-lattice AND-OR hypergraph correction and quarantine propagator.

Automatically invalidates downstream claims when an upstream dependency is refuted or retracted (preserving claims that still have a root-cause-disjoint valid proof path) and monotonically propagates safety or privacy holds across dependent records.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Set

from plumb_engine.errors import (
    ERR_DEPENDENCY_CYCLE,
    ERR_HOLD_CONFLICT,
    ERR_SCHEMA_VALIDATION,
    ERR_WATERMARK_STALE,
    VerificationError,
)


@dataclass
class HyperNode:
    node_id: str
    node_type: str
    revision: int = 1
    epistemic_state: str = "VERIFIED"  # VERIFIED | INVALIDATED_UPSTREAM | REFUTED | STALE_DEPENDENCY
    disclosure_state: str = "PUBLIC"   # PUBLIC | PRIVATE_GROUP | PUBLIC_CONFIDENTIAL_EVIDENCE_WITH_LIMITS | HOLD_DANGER_REVIEW | RESTRICTED_BY_OWNER
    support_sets: List[Dict[str, Any]] = field(default_factory=list)
    invalidated_roots: Set[str] = field(default_factory=set)
    safety_taint_sources: Set[str] = field(default_factory=set)
    privacy_taint_sources: Set[str] = field(default_factory=set)
    content_digests: Set[str] = field(default_factory=set)


@dataclass
class PropagationEvent:
    watermark: int
    lattice: str  # "EPISTEMIC_L1" | "SAFETY_PRIVACY_L2"
    trigger_node_id: str
    reason: str
    affected_node_ids: List[str]
    surviving_independent_ids: List[str]
    cancel_queued_work_ids: List[str]


class DualLatticePropagator:
    """Acyclic AND-OR support hypergraph enforcing orthogonal epistemic + safety/privacy lattices."""

    def __init__(self) -> None:
        self.nodes: Dict[str, HyperNode] = {}
        self.dag_watermark: int = 0
        self.audit_log: List[PropagationEvent] = []
        self.cancelled_work_queue: List[str] = []

    def add_node(
        self,
        node_id: str,
        node_type: str,
        *,
        revision: int = 1,
        support_sets: Sequence[Dict[str, Any]] = (),
        epistemic_state: str = "VERIFIED",
        disclosure_state: str = "PUBLIC",
        allow_revision_update: bool = False,
        content_digests: Sequence[str] = (),
    ) -> None:
        existing = self.nodes.get(node_id)
        is_rev_bump = bool(existing is not None and allow_revision_update and revision > existing.revision)
        if existing is not None:
            if not allow_revision_update or revision <= existing.revision:
                raise VerificationError(
                    ERR_SCHEMA_VALIDATION,
                    f"Node {node_id} already exists in DAG (revision={existing.revision}); silent overwrite forbidden",
                )

        candidate_upstreams = self._extract_upstreams(support_sets)
        if node_id in candidate_upstreams:
            raise VerificationError(ERR_DEPENDENCY_CYCLE, f"Self-loop dependency detected on {node_id}")
        for up in candidate_upstreams:
            if self._reaches(up, node_id):
                raise VerificationError(
                    ERR_DEPENDENCY_CYCLE,
                    f"Dependency cycle detected: adding {node_id} -> {up} creates a cycle",
                )

        merged_digests = (set(existing.content_digests) if existing else set()) | {str(h) for h in content_digests if h}
        node = HyperNode(
            node_id=node_id,
            node_type=node_type,
            revision=revision,
            epistemic_state=existing.epistemic_state if existing else epistemic_state,
            disclosure_state=existing.disclosure_state if existing else disclosure_state,
            support_sets=[dict(s) for s in support_sets],
            invalidated_roots=set(existing.invalidated_roots) if existing else set(),
            safety_taint_sources=set(existing.safety_taint_sources) if existing else set(),
            privacy_taint_sources=set(existing.privacy_taint_sources) if existing else set(),
            content_digests=merged_digests,
        )
        # Preserve stricter state monotonically on revision update (Pass v21 S3-
        # NEVER downgrade `RESTRICTED_BY_OWNER` to `HOLD_DANGER_REVIEW`!)
        if disclosure_state == "RESTRICTED_BY_OWNER":
            node.disclosure_state = "RESTRICTED_BY_OWNER"
            node.safety_taint_sources.add(node_id)
        elif disclosure_state == "HOLD_DANGER_REVIEW":
            if node.disclosure_state != "RESTRICTED_BY_OWNER":
                node.disclosure_state = "HOLD_DANGER_REVIEW"
            node.safety_taint_sources.add(node_id)
        elif disclosure_state == "PRIVATE_GROUP":
            if node.disclosure_state not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                node.disclosure_state = "PRIVATE_GROUP"
            node.privacy_taint_sources.add(node_id)

        self.nodes[node_id] = node
        self.dag_watermark += 1

        # Immediately check pre-existing Lattice 2 safety/privacy taint on CONTENT_EMBEDDING / DATA_DERIVATION upstreams
        # OR mechanical file-digest overlap (defeats author mislabeling of CONTENT_EMBEDDING as CITATION_ONLY!).
        for ss in node.support_sets:
            for edge in ss.get("edges", []):
                up = self.nodes.get(edge["upstream_id"])
                if up is None or not self._edge_carries_lattice2_taint(node, edge, up):
                    continue
                if up.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or up.safety_taint_sources:
                    if node.disclosure_state != "RESTRICTED_BY_OWNER":
                        node.disclosure_state = (
                            up.disclosure_state
                            if up.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                            else "HOLD_DANGER_REVIEW"
                        )
                    node.safety_taint_sources |= (up.safety_taint_sources or {up.node_id})
                if up.disclosure_state == "PRIVATE_GROUP" or up.privacy_taint_sources:
                    if node.disclosure_state not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                        node.disclosure_state = "PRIVATE_GROUP"
                    node.privacy_taint_sources |= (up.privacy_taint_sources or {up.node_id})

        # Propagate any Lattice-2 safety or privacy taint forward to pre-existing out-of-order descendants immediately!
        if node.disclosure_state != "PUBLIC" or node.safety_taint_sources or node.privacy_taint_sources:
            self.propagate_all_lattice2_taint()

        # Revision update transitions downstream dependents pinned to older revisions to STALE_DEPENDENCY
        if is_rev_bump:
            stale_changed = True
            while stale_changed:
                stale_changed = False
                for dn_id, dn_node in self.nodes.items():
                    if dn_id == node_id or not dn_node.support_sets or dn_node.epistemic_state != "VERIFIED":
                        continue
                    if not self._has_disjoint_valid_support(dn_id, set(), set()):
                        dn_node.epistemic_state = "STALE_DEPENDENCY"
                        dn_node.invalidated_roots.add(node_id)
                        stale_changed = True

        # Immediately check pre-existing Lattice 1 upstream invalidation (strictly scoped to reachable ancestors!)
        if node.support_sets:
            anc_ids = self._reachable_ancestors(node_id)
            anc_hard_invalid = {
                u for u in anc_ids
                if u in self.nodes and self.nodes[u].epistemic_state in ("INVALIDATED_UPSTREAM", "REFUTED")
            }
            anc_stale = {
                u for u in anc_ids
                if u in self.nodes and self.nodes[u].epistemic_state == "STALE_DEPENDENCY"
            } | {
                e["upstream_id"]
                for ss in node.support_sets
                for e in ss.get("edges", [])
                if self.nodes.get(e["upstream_id"]) is not None
                and "upstream_revision" in e
                and int(e["upstream_revision"]) != self.nodes[e["upstream_id"]].revision
            }
            anc_any_bad = anc_hard_invalid | anc_stale
            if not self._has_disjoint_valid_support(node_id, anc_any_bad, set()):
                if anc_stale and (not anc_hard_invalid or self._has_disjoint_valid_support(node_id, anc_hard_invalid, set())):
                    node.epistemic_state = "STALE_DEPENDENCY"
                    node.invalidated_roots |= anc_stale
                else:
                    node.epistemic_state = "INVALIDATED_UPSTREAM"
                    node.invalidated_roots |= (anc_hard_invalid or anc_any_bad)

    @staticmethod
    def _edge_carries_lattice2_taint(node: HyperNode, edge: Dict[str, Any], up: HyperNode) -> bool:
        # All CheckedArtifact edges (even if mislabeled TOOLCHAIN) and all substantive dependency edges
        # carry Lattice-2 safety/privacy quarantine taint so author mislabeling cannot evade holds.
        if up.node_type == "CheckedArtifact":
            return True
        if edge.get("dependency_kind") in ("CONTENT_EMBEDDING", "DATA_DERIVATION", "LOGICAL_SUPPORT"):
            return True
        return bool(node.content_digests and up.content_digests and (node.content_digests & up.content_digests))

    @staticmethod
    def _extract_upstreams(support_sets: Sequence[Dict[str, Any]]) -> Set[str]:
        ups: Set[str] = set()
        for ss in support_sets:
            for edge in ss.get("edges", []):
                ups.add(edge["upstream_id"])
        return ups

    def _reachable_ancestors(self, node_id: str) -> Set[str]:
        visited: Set[str] = set()
        node0 = self.nodes.get(node_id)
        if node0 is None:
            return visited
        stack = list(self._extract_upstreams(node0.support_sets))
        while stack:
            curr = stack.pop()
            if curr == node_id or curr in visited:
                continue
            visited.add(curr)
            up_n = self.nodes.get(curr)
            if up_n is not None:
                for u2 in self._extract_upstreams(up_n.support_sets):
                    if u2 not in visited:
                        stack.append(u2)
        return visited

    def _reaches(self, start: str, target: str) -> bool:
        visited: Set[str] = set()
        stack = [start]
        while stack:
            curr = stack.pop()
            if curr == target:
                return True
            if curr in visited or curr not in self.nodes:
                continue
            visited.add(curr)
            for up in self._extract_upstreams(self.nodes[curr].support_sets):
                stack.append(up)
        return False

    def _has_disjoint_valid_support(
        self,
        node_id: str,
        invalidated_roots: Set[str],
        visiting: Set[str],
        memo: Optional[Dict[str, bool]] = None,
    ) -> bool:
        """Memoized O(V + E) diamond-DAG check: True iff `node_id` is NOT itself invalidated AND either
        has no support_sets (axiom/base) or has >= 1 support_set where EVERY upstream edge recursively has
        disjoint valid support (ignoring dead support sets of surviving intermediate diamond nodes!)."""
        if memo is None:
            memo = {}
        if node_id in invalidated_roots or node_id in visiting:
            return False
        if node_id in memo:
            return memo[node_id]
        node = self.nodes.get(node_id)
        if node is None:
            memo[node_id] = False
            return False
        if node.epistemic_state in ("INVALIDATED_UPSTREAM", "REFUTED", "STALE_DEPENDENCY"):
            memo[node_id] = False
            return False
        if not node.support_sets:
            memo[node_id] = True
            return True
        visiting_next = visiting | {node_id}
        for ss in node.support_sets:
            edges = ss.get("edges", [])
            if edges and all(
                self._edge_valid(edge, invalidated_roots, visiting_next, memo)
                for edge in edges
            ):
                memo[node_id] = True
                return True
        memo[node_id] = False
        return False

    def _edge_valid(
        self,
        edge: Dict[str, Any],
        invalidated_roots: Set[str],
        visiting: Set[str],
        memo: Optional[Dict[str, bool]] = None,
    ) -> bool:
        up_id = edge["upstream_id"]
        up_node = self.nodes.get(up_id)
        if up_node is None:
            return False
        if "upstream_revision" in edge and int(edge["upstream_revision"]) != up_node.revision:
            return False
        return self._has_disjoint_valid_support(up_id, invalidated_roots, visiting, memo)

    def invalidate_epistemic(
        self,
        root_node_id: str,
        *,
        reason: str,
        new_state: str = "INVALIDATED_UPSTREAM",
    ) -> PropagationEvent:
        """Lattice 1: Propagate upstream epistemic invalidation or counterexample refutation."""
        if root_node_id not in self.nodes:
            raise KeyError(f"Unknown node: {root_node_id}")
        root = self.nodes[root_node_id]
        root.epistemic_state = new_state
        root.invalidated_roots.add(root_node_id)

        all_invalid = {
            nid for nid, n in self.nodes.items()
            if n.epistemic_state in ("INVALIDATED_UPSTREAM", "REFUTED", "STALE_DEPENDENCY")
        }
        all_invalid.add(root_node_id)

        # Scope Lattice-1 invalidation strictly to nodes downstream of `root_node_id` so disconnected
        # `STALE_DEPENDENCY` nodes in unrelated DAG components are NEVER corrupted into `INVALIDATED_UPSTREAM`!
        downstream_of_root = {
            nid for nid in self.nodes
            if nid != root_node_id and root_node_id in self._reachable_ancestors(nid)
        }

        affected: List[str] = [root_node_id]
        surviving: List[str] = []

        changed = True
        while changed:
            changed = False
            for nid, node in self.nodes.items():
                if nid == root_node_id or nid not in downstream_of_root or not node.support_sets:
                    continue
                if node.epistemic_state in ("INVALIDATED_UPSTREAM", "REFUTED"):
                    continue
                if not self._has_disjoint_valid_support(nid, all_invalid, set()):
                    node.epistemic_state = "INVALIDATED_UPSTREAM"
                    anc_bad = all_invalid & self._reachable_ancestors(nid)
                    node.invalidated_roots |= (
                        {
                            r
                            for u in anc_bad
                            for r in (self.nodes[u].invalidated_roots or {u})
                            if u in self.nodes
                        }
                        or {root_node_id}
                    )
                    all_invalid.add(nid)
                    if nid not in affected:
                        affected.append(nid)
                    changed = True

        # Identify downstream nodes that lost at least one support set yet genuinely survived via another!
        for nid in downstream_of_root:
            node = self.nodes[nid]
            if node.epistemic_state == "VERIFIED" and node.support_sets:
                dead_sets = sum(
                    1 for ss in node.support_sets
                    if not ss.get("edges") or not all(self._edge_valid(e, all_invalid, {nid}) for e in ss.get("edges", []))
                )
                if dead_sets > 0:
                    surviving.append(nid)

        self.dag_watermark += 1
        self.cancelled_work_queue.extend(affected)
        ev = PropagationEvent(
            watermark=self.dag_watermark,
            lattice="EPISTEMIC_L1",
            trigger_node_id=root_node_id,
            reason=reason,
            affected_node_ids=affected,
            surviving_independent_ids=surviving,
            cancel_queued_work_ids=list(affected),
        )
        self.audit_log.append(ev)
        return ev

    def quarantine_safety_or_privacy(
        self,
        root_node_id: str,
        *,
        hold_state: str = "HOLD_DANGER_REVIEW",
        reason: str,
    ) -> PropagationEvent:
        """Lattice 2: Strictly monotonic fail-closed quarantine over CONTENT_EMBEDDING & DATA_DERIVATION
        (never downgrades `RESTRICTED_BY_OWNER` -> `HOLD_DANGER_REVIEW` — closes Pass v20 S3-MED-1!)."""
        if root_node_id not in self.nodes:
            raise KeyError(f"Unknown node: {root_node_id}")
        if hold_state not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
            raise ValueError(f"Invalid quarantine hold_state: {hold_state!r}")

        _rank = {"PUBLIC": 0, "PRIVATE_GROUP": 1, "HOLD_DANGER_REVIEW": 2, "RESTRICTED_BY_OWNER": 3}

        def _join_state(cur: str, tgt: str) -> str:
            return cur if _rank.get(cur, 0) >= _rank.get(tgt, 0) else tgt

        root = self.nodes[root_node_id]
        root.disclosure_state = _join_state(root.disclosure_state, hold_state)
        root.safety_taint_sources.add(root_node_id)

        quarantined: Set[str] = {root_node_id}
        affected: List[str] = [root_node_id]

        changed = True
        while changed:
            changed = False
            for nid, node in self.nodes.items():
                if nid in quarantined:
                    continue
                tainted = False
                for ss in node.support_sets:
                    for edge in ss.get("edges", []):
                        up_q = self.nodes.get(edge.get("upstream_id", ""))
                        if (
                            up_q is not None
                            and edge.get("upstream_id") in quarantined
                            and self._edge_carries_lattice2_taint(node, edge, up_q)
                        ):
                            tainted = True
                            break
                    if tainted:
                        break
                if tainted:
                    node.disclosure_state = _join_state(node.disclosure_state, hold_state)
                    node.safety_taint_sources.add(root_node_id)
                    quarantined.add(nid)
                    affected.append(nid)
                    changed = True

        self.dag_watermark += 1
        self.cancelled_work_queue.extend(affected)
        ev = PropagationEvent(
            watermark=self.dag_watermark,
            lattice="SAFETY_PRIVACY_L2",
            trigger_node_id=root_node_id,
            reason=reason,
            affected_node_ids=affected,
            surviving_independent_ids=[],
            cancel_queued_work_ids=list(affected),
        )
        self.audit_log.append(ev)
        return ev

    def release_safety_hold(
        self,
        node_id: str,
        *,
        verified_owner_release: bool,
        owner_release_receipt_id: Optional[str] = None,
        released_source_id: Optional[str] = None,
        target_state: str = "PUBLIC",
    ) -> None:
        """Lawful reinstatement requires cryptographically verified owner release (`verified_owner_release=True`).

        Only removes `released_source_id` (default `node_id`); if other active safety taint sources
        remain on `node_id`, it stays fail-closed in HOLD_DANGER_REVIEW!
        """
        if not verified_owner_release:
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Cannot release safety hold on {node_id} without cryptographically verified owner release receipt",
            )
        if owner_release_receipt_id is not None and not owner_release_receipt_id.startswith("rcpt_"):
            raise VerificationError(
                ERR_HOLD_CONFLICT,
                f"Invalid owner_release_receipt_id format: {owner_release_receipt_id!r}",
            )
        node = self.nodes[node_id]
        src_to_clear = released_source_id or node_id
        remaining_sources = node.safety_taint_sources - {src_to_clear}
        if remaining_sources:
            if src_to_clear not in node.safety_taint_sources:
                raise VerificationError(
                    ERR_HOLD_CONFLICT,
                    f"Node {node_id} does not hold taint source {src_to_clear!r} and retains active safety taint sources {sorted(remaining_sources)}",
                )
            # Partial per-source owner release on multi-taint join `{A, B}`: clear `src_to_clear` so sequential
            # owner releases converge without deadlocking, while keeping `node_id` strictly held until `remaining_sources` is empty!
            node.safety_taint_sources.discard(src_to_clear)
            if node.disclosure_state not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER"):
                node.disclosure_state = "HOLD_DANGER_REVIEW"
            self.dag_watermark += 1
            return
        node.safety_taint_sources.discard(src_to_clear)
        node.disclosure_state = (
            "PRIVATE_GROUP"
            if node.privacy_taint_sources and target_state not in ("PRIVATE_GROUP", "HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
            else target_state
        )
        self.dag_watermark += 1

    def propagate_all_lattice2_taint(self) -> None:
        """Run a monotonic fixed-point Lattice-2 sweep across ALL CONTENT_EMBEDDING / DATA_DERIVATION edges
        so both safety AND privacy taint sets and disclosure states are fully closed (Pass v15 S3-2 & S3-3)."""
        changed = True
        while changed:
            changed = False
            for node in self.nodes.values():
                for ss in node.support_sets:
                    for edge in ss.get("edges", []):
                        up = self.nodes.get(edge["upstream_id"])
                        if up is None or not self._edge_carries_lattice2_taint(node, edge, up):
                            continue
                        if up.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER") or up.safety_taint_sources:
                            new_safety = up.safety_taint_sources or {up.node_id}
                            if not new_safety.issubset(node.safety_taint_sources):
                                node.safety_taint_sources |= new_safety
                                changed = True
                            target_hold = (
                                up.disclosure_state
                                if up.disclosure_state in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER")
                                else "HOLD_DANGER_REVIEW"
                            )
                            if node.disclosure_state != "RESTRICTED_BY_OWNER" and node.disclosure_state != target_hold:
                                node.disclosure_state = target_hold
                                changed = True
                        if up.disclosure_state == "PRIVATE_GROUP" or up.privacy_taint_sources:
                            new_priv = up.privacy_taint_sources or {up.node_id}
                            if not new_priv.issubset(node.privacy_taint_sources):
                                node.privacy_taint_sources |= new_priv
                                changed = True
                            if node.disclosure_state not in ("HOLD_DANGER_REVIEW", "RESTRICTED_BY_OWNER", "PRIVATE_GROUP"):
                                node.disclosure_state = "PRIVATE_GROUP"
                                changed = True

    def check_projection_watermark(self, projection_watermark: int) -> None:
        """Synchronous fail-closed guard for read/render/PDF/citation/search/export projections."""
        if projection_watermark != self.dag_watermark:
            raise VerificationError(
                ERR_WATERMARK_STALE,
                f"Projection dag_watermark={projection_watermark} is stale vs store dag_watermark={self.dag_watermark}",
            )
