"""Exact graph-theoretic Structural Causal Model (SCM) and DAG identification engine.

Implements textbook Pearl causal identification algorithms in one clean, general module:
- Acyclicity verification (`is_acyclic`)
- Exact Bayes-Ball d-separation (`is_d_separated`)
- Backdoor adjustment criterion (`satisfies_backdoor_criterion`)
- Frontdoor identification criterion (`satisfies_frontdoor_criterion`)
- Pearl Instrumental Variable (IV) validity (`verify_iv_validity`: relevance,
  exclusion restriction in G_underbar_X, and unconfoundedness).
"""

from __future__ import annotations

from collections import defaultdict, deque
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple


class CausalDAG:
    """Directed acyclic graph supporting exact Pearl d-separation and graph surgeries."""

    def __init__(self, edges: Sequence[Tuple[str, str]], nodes: Optional[Iterable[str]] = None) -> None:
        self.children: Dict[str, Set[str]] = defaultdict(set)
        self.parents: Dict[str, Set[str]] = defaultdict(set)
        self.nodes: Set[str] = set(str(n).strip() for n in (nodes or []) if str(n).strip())
        for u_raw, v_raw in edges:
            u = str(u_raw).strip()
            v = str(v_raw).strip()
            if not u or not v:
                continue
            self.nodes.add(u)
            self.nodes.add(v)
            self.children[u].add(v)
            self.parents[v].add(u)

    @classmethod
    def from_dict(cls, spec: Dict[str, Any]) -> "CausalDAG":
        raw_edges = spec.get("edges") or spec.get("directed_edges") or spec.get("arrows") or []
        parsed: List[Tuple[str, str]] = []
        for e in raw_edges:
            if isinstance(e, (list, tuple)) and len(e) == 2:
                parsed.append((str(e[0]), str(e[1])))
            elif isinstance(e, dict) and "from" in e and "to" in e:
                parsed.append((str(e["from"]), str(e["to"])))
            elif isinstance(e, dict) and "source" in e and "target" in e:
                parsed.append((str(e["source"]), str(e["target"])))
            elif isinstance(e, str) and "->" in e:
                parts = [p.strip() for p in e.split("->") if p.strip()]
                for i_p in range(len(parts) - 1):
                    parsed.append((parts[i_p], parts[i_p + 1]))
        return cls(parsed, nodes=spec.get("nodes") or [])

    def is_acyclic(self) -> bool:
        indeg = {n: len(self.parents[n]) for n in self.nodes}
        q = deque([n for n, d in indeg.items() if d == 0])
        visited = 0
        while q:
            u = q.popleft()
            visited += 1
            for v in self.children[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        return visited == len(self.nodes)

    def ancestors(self, targets: Iterable[str]) -> Set[str]:
        anc: Set[str] = set()
        q = deque(str(t) for t in targets if str(t) in self.nodes)
        while q:
            u = q.popleft()
            if u in anc:
                continue
            anc.add(u)
            for p in self.parents[u]:
                if p not in anc:
                    q.append(p)
        return anc

    def descendants(self, sources: Iterable[str]) -> Set[str]:
        desc: Set[str] = set()
        q = deque(str(s) for s in sources if str(s) in self.nodes)
        while q:
            u = q.popleft()
            if u in desc:
                continue
            desc.add(u)
            for c in self.children[u]:
                if c not in desc:
                    q.append(c)
        return desc

    def remove_outgoing(self, cut_nodes: Iterable[str]) -> "CausalDAG":
        """Return mutilated graph G_{\\underline{X}} with all outgoing edges from `cut_nodes` removed."""
        cuts = {str(n) for n in cut_nodes}
        new_edges = [
            (u, v) for u in self.nodes for v in self.children[u] if u not in cuts
        ]
        return CausalDAG(new_edges, nodes=self.nodes)

    def remove_incoming(self, cut_nodes: Iterable[str]) -> "CausalDAG":
        """Return mutilated graph G_{\\overline{X}} with all incoming edges into `cut_nodes` removed."""
        cuts = {str(n) for n in cut_nodes}
        new_edges = [
            (u, v) for u in self.nodes for v in self.children[u] if v not in cuts
        ]
        return CausalDAG(new_edges, nodes=self.nodes)

    def has_directed_path(self, src: str, dst: str, *, blocked: Iterable[str] = ()) -> bool:
        if src not in self.nodes or dst not in self.nodes:
            return False
        blk = {str(b) for b in blocked}
        if src in blk:
            return False
        seen: Set[str] = {src}
        q = deque([src])
        while q:
            u = q.popleft()
            for v in self.children[u]:
                if v == dst:
                    return True
                if v not in blk and v not in seen:
                    seen.add(v)
                    q.append(v)
        return False

    def reachable_bayes_ball(self, start_nodes: Iterable[str], conditioned: Iterable[str] = ()) -> Set[str]:
        """Exact Bayes-Ball reachability returning all nodes d-connected to `start_nodes` given `conditioned`."""
        z_set = {str(z) for z in conditioned if str(z) in self.nodes}
        anc_z = self.ancestors(z_set)

        # Queue stores (node, direction_from_child: bool)
        # direction == "up" means we arrived at `node` from one of its children;
        # direction == "down" means we arrived at `node` from one of its parents.
        q: deque[Tuple[str, str]] = deque()
        visited: Set[Tuple[str, str]] = set()
        reachable: Set[str] = set()

        for s in start_nodes:
            sn = str(s)
            if sn in self.nodes and sn not in z_set:
                q.append((sn, "up"))

        while q:
            u, direction = q.popleft()
            if (u, direction) in visited:
                continue
            visited.add((u, direction))
            if u not in z_set:
                reachable.add(u)

            if direction == "up":
                # Arrived from child -> can travel UP to parents and DOWN to other children iff u not in Z
                if u not in z_set:
                    for p in self.parents[u]:
                        if (p, "up") not in visited:
                            q.append((p, "up"))
                    for c in self.children[u]:
                        if (c, "down") not in visited:
                            q.append((c, "down"))
            else:
                # Arrived from parent:
                # - if u not in Z: travel DOWN to children (chain)
                # - if u in anc(Z): travel UP to parents (collider activation!)
                if u not in z_set:
                    for c in self.children[u]:
                        if (c, "down") not in visited:
                            q.append((c, "down"))
                if u in anc_z:
                    for p in self.parents[u]:
                        if (p, "up") not in visited:
                            q.append((p, "up"))

        return reachable

    def is_d_separated(
        self,
        x_nodes: Iterable[str],
        y_nodes: Iterable[str],
        conditioned: Iterable[str] = (),
    ) -> bool:
        """Return True iff every node in `x_nodes` is d-separated from every node in `y_nodes` given `conditioned`."""
        x_set = {str(x) for x in x_nodes}
        y_set = {str(y) for y in y_nodes}
        reach = self.reachable_bayes_ball(x_set, conditioned=conditioned)
        return len(reach & y_set) == 0


def satisfies_backdoor_criterion(
    dag: CausalDAG,
    treatment: str,
    outcome: str,
    adjustment_set: Iterable[str],
) -> Dict[str, Any]:
    """Verify Pearl's Backdoor Criterion for identifying P(outcome | do(treatment))."""
    if not dag.is_acyclic():
        return {"valid": False, "reason": "Graph contains a directed cycle (not a DAG)."}
    t_n, o_n = str(treatment), str(outcome)
    if t_n not in dag.nodes or o_n not in dag.nodes:
        return {"valid": False, "reason": f"Treatment `{t_n}` and outcome `{o_n}` must both be nodes in the DAG."}
    if t_n == o_n:
        return {"valid": False, "reason": "Treatment and outcome must be distinct nodes."}
    adj = {str(a) for a in adjustment_set}
    if t_n in adj or o_n in adj:
        return {
            "valid": False,
            "reason": f"Adjustment set cannot condition on treatment `{t_n}` or outcome `{o_n}`.",
        }
    missing_adj = sorted(adj - dag.nodes)
    if missing_adj:
        return {"valid": False, "reason": f"Adjustment set contains node(s) absent from DAG: {missing_adj}"}
    desc_x = dag.descendants([t_n]) - {t_n}
    bad_desc = sorted(adj & desc_x)
    if bad_desc:
        return {
            "valid": False,
            "reason": f"Adjustment set contains descendant(s) of treatment `{t_n}`: {bad_desc}",
            "descendant_violations": bad_desc,
        }
    g_under = dag.remove_outgoing([t_n])
    d_sep = g_under.is_d_separated([t_n], [o_n], conditioned=adj)
    return {
        "valid": bool(d_sep),
        "reason": "Satisfies Pearl backdoor criterion" if d_sep else f"Open backdoor path remains between `{t_n}` and `{o_n}` given {sorted(adj)}",
        "adjustment_set": sorted(adj),
    }


def satisfies_frontdoor_criterion(
    dag: CausalDAG,
    treatment: str,
    outcome: str,
    mediators: Iterable[str],
) -> Dict[str, Any]:
    """Verify Pearl's Frontdoor Criterion for `mediators` between `treatment` and `outcome`."""
    if not dag.is_acyclic():
        return {"valid": False, "reason": "Graph contains a directed cycle (not a DAG)."}
    t_n, o_n = str(treatment), str(outcome)
    if t_n not in dag.nodes or o_n not in dag.nodes:
        return {"valid": False, "reason": f"Treatment `{t_n}` and outcome `{o_n}` must both be nodes in the DAG."}
    if t_n == o_n:
        return {"valid": False, "reason": "Treatment and outcome must be distinct nodes."}
    meds = {str(m) for m in mediators}
    if not meds:
        return {"valid": False, "reason": "Frontdoor mediator set must be non-empty."}
    if t_n in meds or o_n in meds:
        return {"valid": False, "reason": f"Frontdoor mediator set cannot include treatment `{t_n}` or outcome `{o_n}`."}
    missing_meds = sorted(meds - dag.nodes)
    if missing_meds:
        return {"valid": False, "reason": f"Frontdoor mediator(s) absent from DAG: {missing_meds}"}
    # 0. At least one genuine directed path X ->* M ->* Y must exist through M
    if not any(dag.has_directed_path(t_n, m) and dag.has_directed_path(m, o_n) for m in meds):
        return {"valid": False, "reason": f"No directed causal path `{t_n}` ->* M ->* `{o_n}` passes through mediator(s) {sorted(meds)}."}
    # 1. M intercepts all directed paths from X to Y
    if dag.has_directed_path(t_n, o_n, blocked=meds):
        return {"valid": False, "reason": f"Unintercepted directed path from `{t_n}` to `{o_n}` bypassing {sorted(meds)}."}
    # 2. No unblocked backdoor path from X to M
    g_under_x = dag.remove_outgoing([t_n])
    if not g_under_x.is_d_separated([t_n], meds, conditioned=()):
        return {"valid": False, "reason": f"Unblocked backdoor path between `{t_n}` and mediator(s) {sorted(meds)}."}
    # 3. All backdoor paths from M to Y are blocked by X
    g_under_m = dag.remove_outgoing(meds)
    if not g_under_m.is_d_separated(meds, [o_n], conditioned=[t_n]):
        return {"valid": False, "reason": f"Backdoor path from mediator(s) {sorted(meds)} to `{o_n}` not blocked by `{t_n}`."}
    return {"valid": True, "reason": "Satisfies Pearl frontdoor criterion", "mediators": sorted(meds)}


def verify_iv_validity(
    dag: CausalDAG,
    instrument: str,
    treatment: str,
    outcome: str,
    *,
    conditioned: Iterable[str] = (),
) -> Dict[str, Any]:
    """Verify Pearl's graphical Instrumental Variable conditions (Definition 7.4.1, *Causality* 2nd ed.):
    1. `(W union {Z}) intersect descendants_G(X) == empty` and `Z, X, Y` distinct & disjoint from `W`,
    2. Relevance: `(Z not-d-sep X | W)_G`,
    3. Exclusion & Unconfoundedness: `(Z d-sep Y | W)_{G_{\\overline{X}}}` (deleting all edges ENTERING `X`).
    """
    if not dag.is_acyclic():
        return {"valid": False, "reason": "Graph contains a directed cycle (not a DAG)."}
    z_node, x_node, y_node = str(instrument), str(treatment), str(outcome)
    cond = {str(c) for c in conditioned}
    violations: List[str] = []
    if len({z_node, x_node, y_node}) < 3:
        violations.append(f"Instrument `{z_node}`, treatment `{x_node}`, and outcome `{y_node}` must be distinct variables.")
    missing_nodes = [n for n in (z_node, x_node, y_node) if n not in dag.nodes]
    if missing_nodes:
        violations.append(f"Variables missing from causal DAG: {missing_nodes}")
    overlap_cond = sorted(cond & {z_node, x_node, y_node})
    if overlap_cond:
        violations.append(f"Conditioning set cannot contain instrument, treatment, or outcome: {overlap_cond}")
    desc_x = (dag.descendants([x_node]) - {x_node}) if x_node in dag.nodes else set()
    anc_x = (dag.ancestors([x_node]) - {x_node}) if x_node in dag.nodes else set()
    if y_node in anc_x:
        violations.append(
            f"Outcome `{y_node}` is a causal ancestor of treatment `{x_node}` (reverse causality forbidden for IV identification)."
        )
    if z_node in desc_x:
        violations.append(f"Instrument `{z_node}` is a causal descendant of treatment `{x_node}` (post-treatment collider/effect forbidden).")
    bad_cond_desc = sorted(cond & desc_x)
    if bad_cond_desc:
        violations.append(f"Conditioning set contains causal descendant(s) of treatment `{x_node}`: {bad_cond_desc}")

    # 1. Relevance: Z is d-connected to X given conditioned in G
    relevant = (not missing_nodes) and (not dag.is_d_separated([z_node], [x_node], conditioned=cond))
    # 2. Exclusion & Unconfoundedness: in G_{\overline{X}} (removing INCOMING edges entering X), Z must be d-separated from Y given cond
    g_over_x = dag.remove_incoming([x_node])
    exclusion_and_unconfounded = (
        (not missing_nodes)
        and (y_node not in anc_x)
        and (z_node not in desc_x)
        and (not bad_cond_desc)
        and (not overlap_cond)
        and g_over_x.is_d_separated([z_node], [y_node], conditioned=cond)
    )

    if not relevant:
        violations.append(f"Instrument `{z_node}` is d-separated from treatment `{x_node}` (fails relevance).")
    if not exclusion_and_unconfounded and not (y_node in anc_x or z_node in desc_x or bad_cond_desc or overlap_cond or missing_nodes):
        violations.append(
            f"Instrument `{z_node}` remains d-connected to outcome `{y_node}` in G_overbar_{x_node} "
            "(violates exclusion restriction or unconfoundedness)."
        )
    return {
        "valid": len(violations) == 0,
        "relevant": relevant,
        "exclusion_and_unconfounded": exclusion_and_unconfounded,
        "violations": violations,
    }
