"""Independent exact solver for teleport-free Tiles: a time-expanded SAT encoding.

Shares no search code with tiles/game.py.  Used only to cross-check the
brute-force solver.  Requires python-sat.
"""
from __future__ import annotations

from itertools import combinations

from pysat.solvers import Cadical153

from .game import Instance


def solve_sat(inst: Instance, want_model: bool = True):
    """Return a winning sequence of tile indices, or None if none exists."""
    n = inst.n
    tiles = inst.tiles
    if all(len(t) == 0 for t in tiles):
        return []
    pairs = [(i, j) for i, j in combinations(range(n), 2) if tiles[i] & tiles[j]]
    if not pairs:
        return None
    # each move deletes >= 2 incidences, and each pair is usable at most once
    T = min(inst.size() // 2, len(pairs))
    counter = [0]

    def new():
        counter[0] += 1
        return counter[0]

    clauses = []
    m = {}      # m[t,i,j]  move i -> j at step t   (t = 0..T-1)
    stop = {}   # stop[t]   the walk has already finished before step t
    al = {}     # al[t,i,f] feature f still on tile i at time t (t = 0..T)
    x = {}      # x[t,(i,j),f]  step t uses pair {i,j} and f is live on both
    for t in range(T + 1):
        for i in range(n):
            for f in tiles[i]:
                al[t, i, f] = new()
    for t in range(T):
        stop[t] = new()
        for (i, j) in pairs:
            m[t, i, j] = new()
            m[t, j, i] = new()
            for f in tiles[i] & tiles[j]:
                x[t, (i, j), f] = new()
    # initial and final board
    for i in range(n):
        for f in tiles[i]:
            clauses.append([al[0, i, f]])
            clauses.append([-al[T, i, f]])
    for t in range(T):
        acts = [stop[t]] + [m[t, i, j] for (i, j) in pairs] + [m[t, j, i] for (i, j) in pairs]
        # exactly one action per step (sequential-counter at-most-one)
        clauses.append(acts)
        prev = None
        for k, a in enumerate(acts):
            if k == 0:
                prev = a
                continue
            s = new()
            clauses.append([-prev, s])
            clauses.append([-a, s])
            clauses.append([-prev, -a])
            prev = s
        # stopping is only allowed on an empty board
        for i in range(n):
            for f in tiles[i]:
                clauses.append([-stop[t], -al[t, i, f]])
        # the walk is continuous: a move into j is followed by a move out of j, or by stop
        if t + 1 < T:
            out = {j: [] for j in range(n)}
            for (i, j) in pairs:
                out[i].append(m[t + 1, i, j])
                out[j].append(m[t + 1, j, i])
            for (i, j) in pairs:
                clauses.append([-m[t, i, j], stop[t + 1]] + out[j])
                clauses.append([-m[t, j, i], stop[t + 1]] + out[i])
        # deletion semantics
        deleted = {}
        for (i, j) in pairs:
            used = new()
            clauses.append([-m[t, i, j], used])
            clauses.append([-m[t, j, i], used])
            clauses.append([-used, m[t, i, j], m[t, j, i]])
            xs = []
            for f in tiles[i] & tiles[j]:
                v = x[t, (i, j), f]
                a, b = al[t, i, f], al[t, j, f]
                clauses.append([-v, used])
                clauses.append([-v, a])
                clauses.append([-v, b])
                clauses.append([v, -used, -a, -b])
                xs.append(v)
                deleted.setdefault((i, f), []).append(v)
                deleted.setdefault((j, f), []).append(v)
            # a standard move must delete something (no teleport)
            clauses.append([-used] + xs)
        for i in range(n):
            for f in tiles[i]:
                a0, a1 = al[t, i, f], al[t + 1, i, f]
                ds = deleted.get((i, f), [])
                # a1 <-> a0 and no deletion
                clauses.append([-a1, a0])
                for d in ds:
                    clauses.append([-a1, -d])
                clauses.append([a1, -a0] + ds)
    with Cadical153(bootstrap_with=clauses) as s:
        if not s.solve():
            return None
        if not want_model:
            return True
        model = set(v for v in s.get_model() if v > 0)
    seq = []
    for t in range(T):
        for (i, j) in pairs:
            if m[t, i, j] in model:
                if not seq:
                    seq.append(i)
                seq.append(j)
            elif m[t, j, i] in model:
                if not seq:
                    seq.append(j)
                seq.append(i)
    return seq
