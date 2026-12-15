"""Independent Tiles rules engine, written from the paper text only
(Alberti et al., FUN 2026, Section 1 "Tiles" and Section 5, Definition 21).

Instance: a list of tiles, each a set of feature names.
Standard move: from the current tile X to a different tile Y such that X and Y
have at least one common non-deleted feature; ALL common non-deleted features
are deleted from both.  No teleports are allowed here.
Solved: every feature deleted from every tile.
"""
import sys, time


class Inst:
    def __init__(self, tiles, names=None):
        self.tiles = [frozenset(t) for t in tiles]
        self.names = list(names) if names is not None else [str(i) for i in range(len(self.tiles))]
        feats = sorted({f for t in self.tiles for f in t})
        self.feats = feats
        self.fid = {f: i for i, f in enumerate(feats)}
        self.masks = tuple(sum(1 << self.fid[f] for f in t) for t in self.tiles)
        self.n = len(self.tiles)

    def sharing_number(self):
        return max((bin(self.masks[i] & self.masks[j]).count("1")
                    for i in range(self.n) for j in range(i)), default=0)

    def feature_counts(self):
        c = {}
        for t in self.tiles:
            for f in t:
                c[f] = c.get(f, 0) + 1
        return c


def referee(inst, walk):
    """Replay a sequence of tile indices.  Returns (ok, message).
    ok is True iff every move is a standard move and the board ends empty."""
    if not walk:
        return (all(m == 0 for m in inst.masks), "empty walk")
    st = list(inst.masks)
    cur = walk[0]
    if not (0 <= cur < inst.n):
        return (False, "bad start tile")
    for step, nxt in enumerate(walk[1:], 1):
        if not (0 <= nxt < inst.n):
            return (False, "bad tile index at step %d" % step)
        if nxt == cur:
            return (False, "step %d: move to the same tile" % step)
        common = st[cur] & st[nxt]
        if common == 0:
            return (False, "step %d: %s -> %s would be a teleport" % (step, inst.names[cur], inst.names[nxt]))
        st[cur] &= ~common
        st[nxt] &= ~common
        cur = nxt
    left = [inst.names[i] for i in range(inst.n) if st[i]]
    if left:
        return (False, "features left on %d tiles, e.g. %s" % (len(left), left[:5]))
    return (True, "ok, %d moves" % (len(walk) - 1))


class Timeout(Exception):
    pass


def brute(inst, time_limit=None, state_limit=None):
    """Exact memoised search over game states (current tile, remaining features of
    every tile).  No structural facts.  Returns (answer, walk, stats);
    answer is True / False / None (None = limits hit)."""
    sys.setrecursionlimit(1000000)
    n = inst.n
    t0 = time.time()
    dead = set()
    stats = {"states": 0}
    if all(m == 0 for m in inst.masks):
        return True, [0] if n else [], stats

    def search(cur, st):
        # iterative DFS; returns walk suffix or None
        stack = [(cur, st, 0)]
        path = [cur]
        while stack:
            cur, st, k = stack.pop()
            if k == 0:
                stats["states"] += 1
                if (stats["states"] & 0xFFFF) == 0:
                    if time_limit and time.time() - t0 > time_limit:
                        raise Timeout()
                    if state_limit and len(dead) > state_limit:
                        raise Timeout()
            mc = st[cur]
            advanced = False
            while k < n:
                y = k
                k += 1
                if y == cur:
                    continue
                c = mc & st[y]
                if not c:
                    continue
                ns = list(st)
                ns[cur] &= ~c
                ns[y] &= ~c
                ns = tuple(ns)
                if not any(ns):
                    return path + [y]
                key = (y, ns)
                if key in dead:
                    continue
                stack.append((cur, st, k))
                stack.append((y, ns, 0))
                path.append(y)
                advanced = True
                break
            if not advanced:
                dead.add((cur, st))
                path.pop()
        return None

    try:
        for s in range(n):
            if inst.masks[s] == 0:
                continue
            if (s, inst.masks) in dead:
                continue
            w = search(s, inst.masks)
            if w is not None:
                ok, msg = referee(inst, w)
                assert ok, msg
                stats["dead"] = len(dead)
                stats["time"] = time.time() - t0
                return True, w, stats
    except Timeout:
        stats["dead"] = len(dead)
        stats["time"] = time.time() - t0
        return None, None, stats
    stats["dead"] = len(dead)
    stats["time"] = time.time() - t0
    return False, None, stats
