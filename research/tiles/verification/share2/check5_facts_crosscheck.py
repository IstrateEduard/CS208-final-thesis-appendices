"""Check 5 (sanity of Facts 1-3 as a NECESSARY condition, own code only):
on random small instances, compare an own brute force over real game states with the own static
SAT test (my_search.SatModel).  The 'only if' proof needs:  solvable  =>  static-feasible.
Also checks the converse direction is NOT claimed (counts instances static-feasible but unsolvable).
"""
import random, sys
from my_search import SatModel

def brute(tiles):
    """tiles: list of frozensets. True iff solvable without teleports (real rules)."""
    n = len(tiles)
    if not any(tiles): return True
    sys.setrecursionlimit(100000)
    dead = set()
    def dfs(state, pos):
        if not any(state): return True
        key = (pos, state)
        if key in dead: return False
        here = state[pos]
        for b in range(n):
            if b != pos:
                c = here & state[b]
                if c:
                    nxt = list(state); nxt[pos] = here - c; nxt[b] = state[b] - c
                    if dfs(tuple(nxt), b): return True
        dead.add(key)
        return False
    start = tuple(tiles)
    return any(dfs(start, s) for s in range(n) if tiles[s])

def static_ok(tiles):
    feat = {}
    for i, t in enumerate(tiles):
        for f in t: feat.setdefault(f, []).append(i)
    if any(len(c) % 2 for c in feat.values()): return False
    nonempty = {i: tiles[i] for i in range(len(tiles)) if tiles[i]}
    if not nonempty: return True
    M = SatModel(feat, nonempty)
    for sol in M.solutions():
        M.solver.delete(); return True
    return False

rng = random.Random(5)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
stats = {"solvable": 0, "static_only": 0, "neither": 0, "VIOLATION(solvable but not static)": 0}
for it in range(N):
    n = rng.randint(4, 8)
    tiles = [set() for _ in range(n)]
    nf = rng.randint(3, 9)
    for f in range(nf):
        k = rng.choice([2, 2, 4, 4, 4, 6]) if n >= 6 else rng.choice([2, 4, 4])
        for i in rng.sample(range(n), k): tiles[i].add(f)
    tiles = [frozenset(t) for t in tiles]
    b = brute(tiles); s = static_ok(tiles)
    if b and not s: stats["VIOLATION(solvable but not static)"] += 1; print("VIOLATION", tiles)
    elif b: stats["solvable"] += 1
    elif s: stats["static_only"] += 1
    else: stats["neither"] += 1
print(N, "random instances:", stats)
