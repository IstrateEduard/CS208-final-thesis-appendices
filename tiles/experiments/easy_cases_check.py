"""Experiment: two polynomial-time statements about Tiles, checked against exhaustive search.

Theorem 7 (research/tiles/tiles_easy_cases.md).  Every tile has at most 2 features.
  Predicted: solvable without teleports  <=>  no non-empty tile, or exactly two non-empty
  tiles and they are equal, or [every feature is on an even number of tiles, the number of
  1-feature tiles is 0 or 2, the tiles are connected through shared features, and (if there
  is no 1-feature tile) the tiles are not all equal].

Theorem 8.  Sharing number at most 1, every feature on an even number of tiles.
  Predicted: the minimum number of teleport moves needed to clear the board is
      sum over connected components c of  max(1, odd_c / 2),  minus 1,
  where odd_c is the number of tiles of odd size in component c.
  The exhaustive side is a shortest-path search over game states in which a standard move
  costs 0 and a teleport (a move to a tile sharing no live feature) costs 1.

usage: python3 tiles/experiments/easy_cases_check.py [boards_A=20000] [boards_B=20000] [seed=7]
"""
import os, sys, random, collections, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import Instance, solve

NA = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
NB = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
t0 = time.time()


def components(tiles):
    """Connected components of the non-empty tiles, linked when they share a feature."""
    live = [i for i, t in enumerate(tiles) if t]
    parent = {i: i for i in live}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    owner = {}
    for i in live:
        for f in tiles[i]:
            if f in owner:
                parent[find(i)] = find(owner[f])
            else:
                owner[f] = i
    comp = collections.defaultdict(list)
    for i in live:
        comp[find(i)].append(i)
    return list(comp.values())


def predict_small_tiles(tiles):
    tiles = [frozenset(t) for t in tiles if t]
    if not tiles:
        return True
    if len(tiles) == 2 and tiles[0] == tiles[1]:
        return True
    count = collections.Counter(f for t in tiles for f in t)
    if any(c % 2 for c in count.values()):
        return False
    n1 = sum(1 for t in tiles if len(t) == 1)
    if n1 not in (0, 2):
        return False
    if len(components(tiles)) != 1:
        return False
    if n1 == 0 and all(t == tiles[0] for t in tiles):
        return False
    return True


def min_teleports(tiles):
    n = len(tiles)
    feats = sorted({f for t in tiles for f in t})
    idx = {f: i for i, f in enumerate(feats)}
    masks = tuple(sum(1 << idx[f] for f in t) for t in tiles)
    if not any(masks):
        return 0
    INF = 10 ** 9
    dist, dq = {}, collections.deque()
    for s in range(n):
        dist[(s, masks)] = 0
        dq.append((s, masks))
    while dq:
        pos, cur = dq.popleft()
        d = dist[(pos, cur)]
        if not any(cur):
            return d
        for b in range(n):
            if b == pos:
                continue
            common = cur[pos] & cur[b]
            if common:
                nxt = list(cur)
                nxt[pos] &= ~common
                nxt[b] &= ~common
                st = (b, tuple(nxt))
                if dist.get(st, INF) > d:
                    dist[st] = d
                    dq.appendleft(st)
            else:
                st = (b, cur)
                if dist.get(st, INF) > d + 1:
                    dist[st] = d + 1
                    dq.append(st)
    return None


def predict_teleports(tiles):
    return max(0, sum(max(1, sum(len(tiles[i]) % 2 for i in c) // 2) for c in components(tiles)) - 1)


# ---- Theorem 7 ----
bad = tot = yes = 0
while tot < NA:
    nf, nt = rng.randint(1, 5), rng.randint(2, 9)
    tiles = [set(rng.sample(range(nf), min(rng.choice([1, 2, 2, 2, 2]), nf))) for _ in range(nt)]
    if rng.random() < 0.3:
        tiles[rng.randrange(nt)] = set(tiles[rng.randrange(nt)])
    count = collections.Counter(f for t in tiles for f in t)
    if any(c % 2 for c in count.values()) and rng.random() < 0.9:
        continue                                  # keep mostly boards that pass the parity test
    got = solve(Instance(tiles)) is not None
    exp = predict_small_tiles(tiles)
    tot += 1
    yes += got
    if got != exp:
        bad += 1
        print("THEOREM 7 MISMATCH", [sorted(t) for t in tiles], "solvable:", got, "predicted:", exp, flush=True)
print(f"Theorem 7: {tot} boards with at most 2 features per tile, {yes} solvable, {tot-yes} not; "
      f"mismatches with the prediction: {bad}", flush=True)

# ---- Theorem 8 ----
bad = tot = 0
hist = collections.Counter()
while tot < NB:
    nt, nf = rng.randint(2, 7), rng.randint(1, 7)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        for i in rng.sample(range(nt), rng.choice([2, 2, 2, 4]) if nt >= 4 else 2):
            tiles[i].add(f)
    if any(len(tiles[a] & tiles[b]) > 1 for a in range(nt) for b in range(a + 1, nt)):
        continue                                  # sharing number at most 1 only
    got, exp = min_teleports(tiles), predict_teleports(tiles)
    tot += 1
    hist[got] += 1
    if got != exp:
        bad += 1
        print("THEOREM 8 MISMATCH", [sorted(t) for t in tiles], "minimum:", got, "predicted:", exp, flush=True)
print(f"Theorem 8: {tot} boards with sharing number at most 1; minimum number of teleports -> number of boards: "
      f"{dict(sorted(hist.items()))}; mismatches with the formula: {bad}", flush=True)
print(f"time: {time.time()-t0:.0f}s")
