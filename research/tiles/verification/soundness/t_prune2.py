"""Cross-check prune level 2 (tsolve2) against the unpruned C solver on (a) random generic Tiles instances,
(b) I(G) for all graphs with n <= 5."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
from networkx.generators.atlas import graph_atlas_g
random.seed(20261119)
nrand = sol = 0
for it in range(1500):
    nt = random.randint(3, 9); nf = random.randint(2, 9)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        k = random.choice([2, 2, 2, 4, 4, 6])
        for i in random.sample(range(nt), min(k, nt - nt % 2 if k > nt else k)):
            tiles[i].add(f)
    tiles = [sorted(t) for t in tiles]
    a, _ = csolve(tiles, 0); b, _ = csolve(tiles, 2, binary="tsolve2"); c, _ = csolve(tiles, 3, binary="tsolve3")
    assert (a is None) == (b is None) == (c is None), tiles
    nrand += 1; sol += a is not None
print("random generic instances:", nrand, "solvable:", sol, "all three modes agree")
ng = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 2 or n > 5: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    t = build(n, edges)
    a, sa = csolve(t, 0); b, sb = csolve(t, 2, binary="tsolve2"); c3, s3 = csolve(t, 3, binary="tsolve3"); assert (c3 is None) == (a is None); sb = (sb, s3)
    assert (a is None) == (b is None), edges
    ng += 1
    if sa > 500000: print(n, len(edges), "states noprune", sa, "prune2", sb)
print("I(G), all graphs n<=5:", ng, "agree")
