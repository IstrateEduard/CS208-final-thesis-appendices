"""Independent implementation of teleport-free Tiles.

Written from the rules text of the FUN 2026 paper only (paragraph "Tiles." in
Section 1.1 and Section 5).  Nothing under tiles/ was read to write this file.

Rules implemented (teleport-free game):
  * an instance is a list (multiset) of tiles, each a set of features;
  * the player starts on any tile;
  * a move goes to a DIFFERENT tile that shares at least one non-deleted
    feature with the current tile; ALL features currently on both tiles are
    deleted from both;
  * a move to a tile sharing no live feature is a teleport and is forbidden;
  * the instance is solved when every tile is empty.
"""
import sys

sys.setrecursionlimit(100000)


class Inst:
    def __init__(self, tiles):
        self.tiles = [frozenset(t) for t in tiles]
        feats = sorted(set().union(*self.tiles) if self.tiles else set(), key=repr)
        self.features = feats
        self.bit = {f: i for i, f in enumerate(feats)}
        self.masks = tuple(sum(1 << self.bit[f] for f in t) for t in self.tiles)
        self.n = len(self.tiles)

    def sharing_number(self):
        return max((len(a & b) for i, a in enumerate(self.tiles)
                    for j, b in enumerate(self.tiles) if i < j), default=0)

    def size(self):
        return sum(len(t) for t in self.tiles)


def replay(inst, seq):
    """Referee.  seq = list of tile indices, seq[0] is the start tile.

    Returns (solved, message, remaining) where remaining is the list of the
    remaining feature sets.  Works on sets, not on the bitmasks, so that it is
    independent of the solver's data representation.
    """
    cur_sets = [set(t) for t in inst.tiles]
    if len(seq) == 0:
        ok = all(len(s) == 0 for s in cur_sets)
        return ok, "empty sequence", cur_sets
    for x in seq:
        if not (isinstance(x, int) and 0 <= x < inst.n):
            return False, "bad tile index %r" % (x,), cur_sets
    cur = seq[0]
    for step, nxt in enumerate(seq[1:], start=1):
        if nxt == cur:
            return False, "move %d: same tile" % step, cur_sets
        common = cur_sets[cur] & cur_sets[nxt]
        if not common:
            return False, "move %d: teleport %d->%d" % (step, cur, nxt), cur_sets
        cur_sets[cur] -= common
        cur_sets[nxt] -= common
        cur = nxt
    if all(len(s) == 0 for s in cur_sets):
        return True, "solved", cur_sets
    return False, "features remain", cur_sets


def _parity_ok(masks):
    x = 0
    for m in masks:
        x ^= m
    return x == 0


def solve_plain(inst, use_parity=False):
    """Exhaustive DFS over states (current tile, live masks) with a memo of
    dead states.  No pruning at all (optionally the parity pre-check)."""
    n = inst.n
    if all(m == 0 for m in inst.masks):
        return [0] if n else []
    if use_parity and not _parity_ok(inst.masks):
        return None
    dead = set()

    def rec(cur, masks):
        if not any(masks):
            return []
        mc = masks[cur]
        if mc == 0:
            return None
        key = (cur, masks)
        if key in dead:
            return None
        for y in range(n):
            if y == cur:
                continue
            c = mc & masks[y]
            if c:
                lst = list(masks)
                lst[cur] = mc & ~c
                lst[y] = masks[y] & ~c
                r = rec(y, tuple(lst))
                if r is not None:
                    return [y] + r
        dead.add(key)
        return None

    for s in range(n):
        if inst.masks[s] == 0:
            continue
        r = rec(s, inst.masks)
        if r is not None:
            return [s] + r
    return None


def solve(inst, stats=None):
    """Exhaustive DFS with memo plus three SOUND prunings:
      (P1) parity: every feature must be on an even number of tiles
           (invariant of the rules; a feature on an odd number can never go);
      (P2) reachability: every non-empty tile must be reachable from the
           current tile in the graph 'share a live feature' (sharing only
           shrinks over time);
      (P3) leaves: a non-empty tile X != current with exactly one share
           neighbour Y can only be entered from Y and can then never be left,
           so it must be the last tile; two such tiles => dead.
    """
    n = inst.n
    if all(m == 0 for m in inst.masks):
        return [0] if n else []
    if not _parity_ok(inst.masks):
        return None
    dead = set()
    counter = [0]

    def prune(cur, masks):
        # P2 + P3
        adj = [0] * n
        for i in range(n):
            mi = masks[i]
            if not mi:
                continue
            for j in range(i + 1, n):
                if mi & masks[j]:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
        seen = 1 << cur
        frontier = 1 << cur
        while frontier:
            new = 0
            f = frontier
            while f:
                low = f & -f
                i = low.bit_length() - 1
                new |= adj[i]
                f ^= low
            frontier = new & ~seen
            seen |= new
        leaves = 0
        for i in range(n):
            if masks[i]:
                if not (seen >> i) & 1:
                    return True
                if i != cur and (adj[i] & (adj[i] - 1)) == 0:
                    leaves += 1
                    if leaves > 1:
                        return True
        return False

    def rec(cur, masks):
        if not any(masks):
            return []
        mc = masks[cur]
        if mc == 0:
            return None
        key = (cur, masks)
        if key in dead:
            return None
        counter[0] += 1
        if prune(cur, masks):
            dead.add(key)
            return None
        for y in range(n):
            if y == cur:
                continue
            c = mc & masks[y]
            if c:
                lst = list(masks)
                lst[cur] = mc & ~c
                lst[y] = masks[y] & ~c
                r = rec(y, tuple(lst))
                if r is not None:
                    return [y] + r
        dead.add(key)
        return None

    ans = None
    for s in range(n):
        if inst.masks[s] == 0:
            continue
        r = rec(s, inst.masks)
        if r is not None:
            ans = [s] + r
            break
    if stats is not None:
        stats["states"] = counter[0]
    return ans


def solve2(inst, stats=None, max_states=None):
    """solve() plus one more SOUND pruning, for the larger instances.

      (P4) forced-degree parity.  In any completion from a state, each pair of
           tiles is used by at most one move (after a move the two tiles share
           nothing, for ever), so the completion is a trail, starting at the
           current tile, in the graph P' of used pairs, and it uses every edge
           of P' once.  For a tile X let N(X) = tiles sharing a live feature
           with X now, and F(X) = tiles Y such that some live feature of X is
           live on exactly X and Y.  Then F(X) <= nbrs_{P'}(X) <= N(X).
           If F(X) = N(X) the degree of X in P' is known.  A trail has odd
           degree only at its two ends (if distinct).  So:
             - two tiles other than the current one with known odd degree: dead;
             - current tile with known even degree (trail must be closed) and
               some other tile with known odd degree: dead.
           (P3 of solve() is the special case |N(X)| = 1.)

    Raises RuntimeError if max_states is exceeded.
    """
    n = inst.n
    if all(m == 0 for m in inst.masks):
        return [0] if n else []
    if not _parity_ok(inst.masks):
        return None
    dead = set()
    counter = [0]

    def prune(cur, masks):
        ones = twos = threes = 0
        for m in masks:
            threes |= twos & m
            twos |= ones & m
            ones |= m
        ex2 = twos & ~threes
        adj = [0] * n
        fadj = [0] * n
        for i in range(n):
            mi = masks[i]
            if not mi:
                continue
            for j in range(i + 1, n):
                c = mi & masks[j]
                if c:
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                    if c & ex2:
                        fadj[i] |= 1 << j
                        fadj[j] |= 1 << i
        seen = 1 << cur
        frontier = 1 << cur
        while frontier:
            new = 0
            f = frontier
            while f:
                low = f & -f
                i = low.bit_length() - 1
                new |= adj[i]
                f ^= low
            frontier = new & ~seen
            seen |= new
        odd = 0
        for i in range(n):
            if masks[i]:
                if not (seen >> i) & 1:
                    return True
                if i != cur and adj[i] == fadj[i] and bin(adj[i]).count("1") % 2 == 1:
                    odd += 1
                    if odd > 1:
                        return True
        if odd and adj[cur] == fadj[cur] and bin(adj[cur]).count("1") % 2 == 0:
            return True
        return False

    def rec(cur, masks):
        if not any(masks):
            return []
        mc = masks[cur]
        if mc == 0:
            return None
        key = (cur, masks)
        if key in dead:
            return None
        counter[0] += 1
        if max_states is not None and counter[0] > max_states:
            raise RuntimeError("state limit")
        if prune(cur, masks):
            dead.add(key)
            return None
        for y in range(n):
            if y == cur:
                continue
            c = mc & masks[y]
            if c:
                lst = list(masks)
                lst[cur] = mc & ~c
                lst[y] = masks[y] & ~c
                r = rec(y, tuple(lst))
                if r is not None:
                    return [y] + r
        dead.add(key)
        return None

    ans = None
    try:
        for s in range(n):
            if inst.masks[s] == 0:
                continue
            r = rec(s, inst.masks)
            if r is not None:
                ans = [s] + r
                break
    finally:
        if stats is not None:
            stats["states"] = counter[0]
    return ans
