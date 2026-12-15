"""The Tiles game exactly as formalised in Alberti et al. (FUN 2026, Section 5).

An instance is a multiset of tiles; each tile is a set of features.
A *standard move* goes from the current tile to a different tile that shares at
least one non-deleted feature with it, and deletes ALL their common non-deleted
features from both tiles.  A puzzle is *solved without teleports* if a sequence
of standard moves deletes every feature from every tile.

Nothing in this file knows anything about the hardness proof: it only encodes
the rules, a referee (`simulate`) and a brute-force solver (`solve`).
"""
from __future__ import annotations

import sys
from typing import Hashable, Iterable, Sequence


class Instance:
    """A Tiles instance. `tiles` is a list of feature collections (a multiset of sets)."""

    def __init__(self, tiles: Sequence[Iterable[Hashable]], names: Sequence[str] | None = None):
        self.tiles = [frozenset(t) for t in tiles]
        feats = sorted({f for t in self.tiles for f in t}, key=repr)
        self.features = feats
        self.fidx = {f: i for i, f in enumerate(feats)}
        self.masks = tuple(sum(1 << self.fidx[f] for f in t) for t in self.tiles)
        self.n = len(self.tiles)
        self.names = list(names) if names is not None else [str(i) for i in range(self.n)]

    def size(self) -> int:
        """Size as defined in the paper: total number of (tile, feature) incidences."""
        return sum(len(t) for t in self.tiles)

    def sharing_number(self) -> int:
        best = 0
        for i in range(self.n):
            for j in range(i + 1, self.n):
                best = max(best, len(self.tiles[i] & self.tiles[j]))
        return best

    def feature_degrees(self) -> dict:
        deg = {f: 0 for f in self.features}
        for t in self.tiles:
            for f in t:
                deg[f] += 1
        return deg


def simulate(inst: Instance, seq: Sequence[int]):
    """Referee. Play `seq` (tile indices, first entry = starting tile) with standard moves only.

    Returns (ok, message). ok is True iff every move is a legal standard move
    (deletes at least one feature) and at the end no feature is left anywhere.
    """
    cur = list(inst.masks)
    if len(seq) == 0:
        return (not any(cur)), ("ok" if not any(cur) else "empty sequence but features remain")
    for k in range(1, len(seq)):
        a, b = seq[k - 1], seq[k]
        if a == b:
            return False, f"move {k}: stays on tile {inst.names[a]}"
        common = cur[a] & cur[b]
        if common == 0:
            return False, f"move {k}: teleport {inst.names[a]} -> {inst.names[b]} (no live common feature)"
        cur[a] &= ~common
        cur[b] &= ~common
    if any(cur):
        left = sum(bin(m).count("1") for m in cur)
        return False, f"{left} feature occurrences remain"
    return True, "ok"


def _prunable(cur: tuple, pos: int, n: int) -> bool:
    """Sound dead-end tests. True means: no completion exists from this state.

    (1) the current tile is empty but something is left (a teleport would be needed);
    (2) some non-empty tile cannot be reached from the current tile through pairs
        that still share a live feature (live sharing only ever shrinks);
    (3) two different non-current tiles each have exactly one live neighbour:
        such a tile can only be the last tile of the walk.
    """
    if cur[pos] == 0:
        return True
    live = [i for i in range(n) if cur[i]]
    nb = {i: [j for j in live if j != i and cur[i] & cur[j]] for i in live}
    # (2) connectivity
    seen = {pos}
    stack = [pos]
    while stack:
        x = stack.pop()
        for y in nb[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != len(live):
        return True
    # (3) dead-end tiles
    ends = 0
    for i in live:
        if i != pos and len(nb[i]) == 1:
            ends += 1
            if ends > 1:
                return True
    return False


def solve(inst: Instance, node_limit: int | None = None, stats: dict | None = None):
    """Exhaustive search for a teleport-free solution.

    Returns a list of tile indices (a winning sequence), or None if no solution
    exists.  Raises RuntimeError if `node_limit` search nodes are exceeded.
    Memoises on (current tile, full board state), so the answer is exact.
    """
    n = inst.n
    masks = inst.masks
    if not any(masks):
        return []
    # parity invariant from the paper: every feature must be on an even number of tiles
    for d in inst.feature_degrees().values():
        if d % 2:
            return None
    sys.setrecursionlimit(max(10000, 4 * inst.size() + 1000))
    dead: set = set()
    nodes = 0

    def dfs(cur: tuple, pos: int, path: list):
        nonlocal nodes
        if not any(cur):
            return path
        key = (pos, cur)
        if key in dead:
            return None
        nodes += 1
        if node_limit is not None and nodes > node_limit:
            raise RuntimeError("node limit exceeded")
        if _prunable(cur, pos, n):
            dead.add(key)
            return None
        here = cur[pos]
        for b in range(n):
            if b == pos:
                continue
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

    result = None
    for start in range(n):
        if masks[start] == 0:
            continue
        result = dfs(masks, start, [start])
        if result is not None:
            break
    if stats is not None:
        stats["nodes"] = nodes
        stats["dead_states"] = len(dead)
    return result


def solve_plain(inst: Instance, node_limit: int | None = None):
    """Same search as `solve` but with NO pruning rules at all (only memoisation).

    Slower; exists so that the pruning rules themselves can be cross-checked.
    """
    n = inst.n
    masks = inst.masks
    if not any(masks):
        return []
    sys.setrecursionlimit(max(10000, 4 * inst.size() + 1000))
    dead: set = set()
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
            raise RuntimeError("node limit exceeded")
        here = cur[pos]
        for b in range(n):
            if b != pos and here & cur[b]:
                common = here & cur[b]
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

    for start in range(n):
        if masks[start]:
            r = dfs(masks, start, [start])
            if r is not None:
                return r
    return None
