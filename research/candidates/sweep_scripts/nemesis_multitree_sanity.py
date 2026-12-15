"""Quick sanity test (NOT a proof): Nemesis on trees with edge multiplicities.
Rules (Berge, Dailly, Gerard, FUN 2026): each round the fugitive moves along a remaining edge, then the Nemesis
removes one copy of one edge anywhere. Fugitive wins on reaching an exit. Compare exhaustive game search with
a bottom-up formula:  need(v) = max(0, sum_c min(mult(v,c), need(c)) - 1),  need(exit) = infinity."""
import random, sys
from functools import lru_cache
sys.setrecursionlimit(100000)
INF = 10**9

def brute(n, edges, mult, exits, s):
    adj = {v: [] for v in range(n)}
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i)); adj[v].append((u, i))
    @lru_cache(maxsize=None)
    def fug(pos, m):          # fugitive to move; True if fugitive wins
        for y, i in adj[pos]:
            if m[i] == 0: continue
            if y in exits: return True
            if nem(y, m): return True
        return False
    @lru_cache(maxsize=None)
    def nem(pos, m):          # Nemesis to move; True if fugitive still wins
        any_edge = False
        for i in range(len(m)):
            if m[i] > 0:
                any_edge = True
                m2 = m[:i] + (m[i] - 1,) + m[i + 1:]
                if not fug(pos, m2): return False
        return True if any_edge else False
    if s in exits: return True
    return fug(s, tuple(mult))

def formula(n, edges, mult, exits, s):
    adj = {v: [] for v in range(n)}
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i)); adj[v].append((u, i))
    def need(v, parent):
        if v in exits: return INF
        tot = 0
        for c, i in adj[v]:
            if c == parent: continue
            tot += min(mult[i], need(c, v))
        return max(0, tot - 1)
    if s in exits: return True
    return any(need(c, s) > 0 for c, i in adj[s])

rng = random.Random(2026)
bad = 0; wins = 0; T = 4000
for _ in range(T):
    n = rng.randint(2, 8)
    edges = [(rng.randrange(v), v) for v in range(1, n)]
    mult = [rng.choice([1, 1, 2, 3]) for _ in edges]
    deg = [0] * n
    for u, v in edges: deg[u] += 1; deg[v] += 1
    leaves = [v for v in range(n) if deg[v] == 1]
    exits = frozenset(v for v in leaves if rng.random() < 0.7)
    s = rng.randrange(n)
    b = brute(n, edges, mult, exits, s); f = formula(n, edges, mult, exits, s)
    wins += b; bad += (b != f)
print(f'{T} random trees (<=8 vertices, multiplicities 1..3): fugitive wins in {wins}, formula mismatches = {bad}')
