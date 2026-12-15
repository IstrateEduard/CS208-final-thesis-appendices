import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[4]))
from slib import *
from tiles.game import Instance, solve, simulate
from tiles.reduction_v2 import build_instance
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
# 1. my builder == note's builder (as multisets of feature-sets up to renaming): compare intersection matrices
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 1 or n > 5: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    mine = build(n, edges); theirs = build_instance(n, edges).tiles
    for i in range(3*n):
        assert len(mine[i]) == len(theirs[i])
        for j in range(3*n):
            assert len(set(mine[i]) & set(mine[j])) == len(theirs[i] & theirs[j])
print("builders agree on all graphs n<=5")
# 2. C solver (prune 0 and 1) vs tiles.game.solve on all graphs n<=4 (incl. disconnected) 
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 1 or n > 4: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    t = build(n, edges)
    s0, st0 = csolve(t, 0); s1, st1 = csolve(t, 1)
    sp = solve(Instance(t))
    assert (s0 is None) == (s1 is None) == (sp is None), (n, edges)
    print(n, edges, "solvable" if s0 else "unsolvable", "states noprune/prune", st0, st1)
