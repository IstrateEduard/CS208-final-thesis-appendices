"""Third exact solver: the partner-structure formulation handed to a SAT solver.

Same mathematical basis as tiles/static_solver.py (Facts 1-3 of the proof note):

  solvable  <=>  there are perfect matchings M_f of N(f), one per feature f, such that
                 (a) in P = union of the M_f at most two tiles have odd degree,
                 (b) P is connected on the non-empty tiles,
                 (c) some legal game walk that only uses pairs of P clears the board.

(a) is encoded in CNF (one-hot matching choice, pair variables, XOR chains, a
cardinality constraint); (b) is enforced lazily with cut clauses; (c) is checked
by the real-rules walk search for every candidate P, which is then blocked.

`static_feasible(inst)` answers only (a)+(b): if it returns None the instance is
certainly unsolvable, with no walk search involved.
"""
from __future__ import annotations

from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

from .game import Instance
from .static_solver import _perfect_matchings, walk_on_pairs


class StaticModel:
    def __init__(self, inst: Instance):
        self.inst = inst
        n = inst.n
        self.top = 0
        self.clauses = []
        self.carriers = {f: [i for i in range(n) if f in inst.tiles[i]] for f in inst.features}
        self.parity_ok = all(len(c) % 2 == 0 for c in self.carriers.values())
        self.nonempty = [i for i in range(n) if inst.tiles[i]]
        if not self.parity_ok or not self.nonempty:
            return
        self.mvar = {}            # (feature, k) -> var: feature uses its k-th matching
        self.matchings = {}
        self.yvar = {}            # pair -> var: the pair is used
        users = {}
        for f in inst.features:
            ms = list(_perfect_matchings(self.carriers[f]))
            self.matchings[f] = ms
            lits = []
            for k, m in enumerate(ms):
                v = self._new()
                self.mvar[f, k] = v
                lits.append(v)
                for a, b in m:
                    p = (a, b) if a < b else (b, a)
                    users.setdefault(p, []).append(v)
            self.clauses.append(lits)
            for i in range(len(lits)):
                for j in range(i + 1, len(lits)):
                    self.clauses.append([-lits[i], -lits[j]])
        for p, us in users.items():
            y = self._new()
            self.yvar[p] = y
            self.clauses.append([-y] + us)
            for u in us:
                self.clauses.append([-u, y])
        # odd[X] <-> XOR of the pair variables at X
        self.odd = {}
        at = {i: [] for i in range(n)}
        for (a, b), y in self.yvar.items():
            at[a].append(y)
            at[b].append(y)
        for i in self.nonempty:
            acc = None
            for y in at[i]:
                if acc is None:
                    acc = y
                else:
                    t = self._new()
                    self.clauses += [[-t, acc, y], [-t, -acc, -y], [t, -acc, y], [t, acc, -y]]
                    acc = t
            self.odd[i] = acc
        odd_lits = list(self.odd.values())
        if len(odd_lits) > 2:
            enc = CardEnc.atmost(lits=odd_lits, bound=2, top_id=self.top, encoding=EncType.seqcounter)
            self.top = max(self.top, enc.nv)
            self.clauses += enc.clauses

    def _new(self):
        self.top += 1
        return self.top

    def candidates(self, stats=None):
        """Yield (pairs, odd_tiles) for every connected, parity-feasible pair set P (each P once)."""
        if not self.parity_ok or not self.nonempty:
            return
        cuts = blocked = 0
        with Cadical153(bootstrap_with=self.clauses) as s:
            while s.solve():
                model = set(v for v in s.get_model() if v > 0)
                pairs = [p for p, y in self.yvar.items() if y in model]
                adj = {i: [] for i in self.nonempty}
                for a, b in pairs:
                    adj[a].append(b)
                    adj[b].append(a)
                seen = {self.nonempty[0]}
                stack = [self.nonempty[0]]
                while stack:
                    x = stack.pop()
                    for z in adj[x]:
                        if z not in seen:
                            seen.add(z)
                            stack.append(z)
                if len(seen) != len(self.nonempty):
                    # some pair must leave the component of the first tile
                    cut = [y for (a, b), y in self.yvar.items() if (a in seen) != (b in seen)]
                    cuts += 1
                    if stats is not None:
                        stats["cut_clauses"] = cuts
                    if not cut:
                        return
                    s.add_clause(cut)
                    continue
                odd = [i for i, v in self.odd.items() if v in model]
                yield pairs, odd
                blocked += 1
                if stats is not None:
                    stats["candidates"] = blocked
                inside = set(pairs)
                s.add_clause([-self.yvar[p] for p in pairs] + [y for p, y in self.yvar.items() if p not in inside])


def static_feasible(inst: Instance, stats=None):
    """Return one connected parity-feasible pair set (pairs, odd), or None if there is none.
    None proves the instance has no teleport-free solution."""
    for cand in StaticModel(inst).candidates(stats):
        return cand
    return None


def solve_static_sat(inst: Instance, stats=None, node_limit=None):
    """Exact solver: a winning walk or None."""
    if not any(inst.masks):
        return []
    for pairs, odd in StaticModel(inst).candidates(stats):
        w = walk_on_pairs(inst, pairs, odd, node_limit)
        if w is not None:
            return w
    return None
