"""A second exact solver, organised around the 'partner' structure of a solution.

Facts used (proved in research/tiles/tiles_np_complete.md, Section 3):
  * in a teleport-free solution each feature f pairs up the tiles that carry it
    (tile X loses f at a move to its partner p_f(X), which loses f at the same move);
  * the pairs used by the solution are exactly the pairs {X, p_f(X)};
  * the solution walks along each used pair exactly once, so in the graph P of
    used pairs every tile has even degree except possibly two, and P is connected.

So:  the instance is solvable  <=>  for SOME choice of a perfect matching M_f of
N(f) for every feature f, the graph P = union of the M_f passes the parity and
connectivity test AND there is a legal game walk that only uses pairs of P and
clears the board.  This file enumerates all choices (with pruning on parity) and
then searches for the walk with the real rules.

It is exact, but organised completely differently from tiles/game.py::solve, and
it scales to much larger instances when few choices pass the parity test.
"""
from __future__ import annotations

import sys
from .game import Instance, _prunable


def _perfect_matchings(items):
    if not items:
        yield []
        return
    a = items[0]
    for k in range(1, len(items)):
        b = items[k]
        rest = items[1:k] + items[k + 1:]
        for m in _perfect_matchings(rest):
            yield [(a, b)] + m


def decompositions(inst: Instance, stats: dict | None = None):
    """Yield (pairs, odd_tiles, matching_by_feature) for every choice of matchings whose
    union graph is connected on the non-empty tiles and has at most two odd-degree tiles."""
    n = inst.n
    carriers = {f: [i for i in range(n) if f in inst.tiles[i]] for f in inst.features}
    if any(len(c) % 2 for c in carriers.values()):
        return
    options = {f: list(_perfect_matchings(carriers[f])) for f in inst.features}
    # order features so that tiles get completed early (parity can then prune)
    todo = {i: set(inst.tiles[i]) for i in range(n)}
    order, placed = [], set()
    while len(placed) < len(inst.features):
        i = min((i for i in range(n) if todo[i]), key=lambda i: (len(todo[i]), i))
        for f in sorted(todo[i], key=repr):
            order.append(f)
            placed.add(f)
            for c in carriers[f]:
                todo[c].discard(f)
    remaining = [len(inst.tiles[i]) for i in range(n)]
    partners = [dict() for _ in range(n)]      # partner tile -> multiplicity
    chosen = {}
    odd = []
    nodes = 0
    nonempty = [i for i in range(n) if inst.tiles[i]]

    def connected(pairs):
        adj = {i: [] for i in nonempty}
        for a, b in pairs:
            adj[a].append(b)
            adj[b].append(a)
        seen = {nonempty[0]}
        stack = [nonempty[0]]
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return len(seen) == len(nonempty)

    def rec(k):
        nonlocal nodes
        nodes += 1
        if k == len(order):
            pairs = set()
            for f, m in chosen.items():
                for a, b in m:
                    pairs.add((a, b) if a < b else (b, a))
            if connected(pairs):
                yield pairs, list(odd), dict(chosen)
            return
        f = order[k]
        for m in options[f]:
            pushed_odd = 0
            ok = True
            touched = []
            for a, b in m:
                for x, y in ((a, b), (b, a)):
                    partners[x][y] = partners[x].get(y, 0) + 1
                    remaining[x] -= 1
                    touched.append((x, y))
                    if remaining[x] == 0 and len(partners[x]) % 2 == 1:
                        odd.append(x)
                        pushed_odd += 1
            if len(odd) > 2:
                ok = False
            if ok:
                chosen[f] = m
                yield from rec(k + 1)
                del chosen[f]
            for _ in range(pushed_odd):
                odd.pop()
            for x, y in touched:
                remaining[x] += 1
                partners[x][y] -= 1
                if partners[x][y] == 0:
                    del partners[x][y]

    if not nonempty:
        return
    yield from rec(0)
    if stats is not None:
        stats["decomposition_nodes"] = nodes


def walk_on_pairs(inst: Instance, pairs, odd, node_limit: int | None = None):
    """Search for a legal clearing walk that only moves along the given pairs."""
    n = inst.n
    allowed = [[] for _ in range(n)]
    for a, b in pairs:
        allowed[a].append(b)
        allowed[b].append(a)
    sys.setrecursionlimit(max(10000, 4 * inst.size() + 1000))
    dead = set()
    nodes = 0

    def dfs(cur, pos, path):
        nonlocal nodes
        if not any(cur):
            return path
        key = (pos, cur)
        if key in dead:
            return None
        nodes += 1
        if node_limit is not None and nodes > node_limit:
            raise RuntimeError("node limit exceeded in walk search")
        if _prunable(cur, pos, n):
            dead.add(key)
            return None
        here = cur[pos]
        for b in allowed[pos]:
            common = here & cur[b]
            if common:
                nxt = list(cur)
                nxt[pos] &= ~common
                nxt[b] &= ~common
                path.append(b)
                r = dfs(tuple(nxt), b, path)
                if r is not None:
                    return r
                path.pop()
        dead.add(key)
        return None

    starts = list(odd) if odd else [i for i in range(n) if inst.tiles[i]]
    for s in starts:
        r = dfs(inst.masks, s, [s])
        if r is not None:
            return r
    return None


def solve_static(inst: Instance, stats: dict | None = None, node_limit: int | None = None):
    """Exact: returns a winning walk or None."""
    if not any(inst.masks):
        return []
    count = 0
    for pairs, odd, _ in decompositions(inst, stats):
        count += 1
        w = walk_on_pairs(inst, pairs, odd, node_limit)
        if w is not None:
            if stats is not None:
                stats["feasible_decompositions_tried"] = count
            return w
    if stats is not None:
        stats["feasible_decompositions_tried"] = count
    return None


def count_feasible_decompositions(inst: Instance, limit: int | None = None) -> int:
    """How many matching choices pass the parity + connectivity test (no walk search)."""
    c = 0
    for _ in decompositions(inst):
        c += 1
        if limit is not None and c >= limit:
            break
    return c
