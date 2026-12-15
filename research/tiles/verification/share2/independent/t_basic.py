import networkx as nx, itertools, random
from engine import Inst, referee, brute
from builder import build

# engine sanity: tiny instances
# two identical tiles {a}: solvable
assert brute(Inst([{"a"}, {"a"}]))[0] is True
# claw example from tiles_np_complete.md Section 4: not solvable
X = Inst([{"a1","a2","b1","b2","c1","c2"}, {"a1","a2"}, {"b1","b2"}, {"c1","c2"}])
print("claw example:", brute(X)[0])
# triangle of sharing-1: tiles {a,b},{b,c},{a,c}: solvable
print("triangle:", brute(Inst([{"a","b"},{"b","c"},{"a","c"}]))[0])
# feature on 4 tiles
print("4 equal tiles {a}:", brute(Inst([{"a"}]*4))[0], "(needs teleport => False)")

# builder checks against the claims of Section 1
for G in [nx.complete_graph(4), nx.cycle_graph(3), nx.path_graph(2), nx.empty_graph(1), nx.petersen_graph()]:
    inst, idx, ports = build(G)
    cnt = inst.feature_counts()
    sizes = sorted(set(len(t) for t in inst.tiles))
    print(G.number_of_nodes(), G.number_of_edges(), "tiles", inst.n, "share", inst.sharing_number(),
          "feature multiplicities", sorted(set(cnt.values())), "tile sizes", sizes,
          "distinct tiles", len(set(inst.tiles)) == inst.n)
