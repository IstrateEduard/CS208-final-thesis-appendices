"""Cross-check tsolve4 (canon + prune level 2/3) against the unpruned plain C solver."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
from networkx.generators.atlas import graph_atlas_g
random.seed(7)
nrand = sol = 0
for it in range(500):
    nt = random.randint(3, 9); nf = random.randint(2, 10)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        k = random.choice([2, 2, 2, 4, 4, 6])
        k = min(k, nt - nt % 2)
        for i in random.sample(range(nt), k):
            tiles[i].add(f)
    tiles = [sorted(t) for t in tiles]
    a, _ = csolve(tiles, 0)
    for pr in (0, 1, 2):
        b, _ = csolve(tiles, pr, binary="tsolve4")
        assert (a is None) == (b is None), (pr, tiles)
    nrand += 1; sol += a is not None
print("random generic instances:", nrand, "solvable:", sol, "unsolvable:", nrand - sol, "-> tsolve4 (canon; prune 0,1,2) agrees with plain solver")
ng = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 2 or n > 5: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    t = build(n, edges)
    a, sa = csolve(t, 0); b, sb = csolve(t, 2, binary="tsolve4"); c, sc = csolve(t, 0, binary="tsolve4")
    assert (a is None) == (b is None) == (c is None), edges
    ng += 1
    if sa > 500000: print(n, len(edges), "states plain", sa, "canon only", sc, "canon+prune2", sb)
print("I(G), all graphs n<=5:", ng, "agree")
