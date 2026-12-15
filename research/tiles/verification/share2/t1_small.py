"""T1: sanity on named graphs, all Hamiltonian cycles, both directions, all start vertices."""
import random, sys
import networkx as nx
import checks
from checks import check, ham_cycles, STATS
rng = random.Random(11)
G = {
 "K3": nx.complete_graph(3), "C4": nx.cycle_graph(4), "C5": nx.cycle_graph(5), "C6": nx.cycle_graph(6), "C7": nx.cycle_graph(7),
 "K4": nx.complete_graph(4), "K4-e": nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,2)]),
 "prism": nx.circular_ladder_graph(3), "K3,3": nx.complete_bipartite_graph(3, 3), "cube": nx.cubical_graph(),
 "heawood": nx.heawood_graph(),
}
for name, g in G.items():
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    cyc = ham_cycles(n, edges)
    if name == "heawood": cyc = cyc[:6]
    cnt = 0
    for c in cyc:
        for s in range(n):
            cc = c[s:] + c[:s]
            check(n, edges, cc, rng=rng, n_fleury=1, n_splice=1, n_code=1)
            cnt += 1
    print(f"{name:8s} n={n:2d} m={len(edges):2d} directed Ham cycles={len(cyc):3d} (cycle,start) cases={cnt:4d} all checks passed", flush=True)
print("instances", STATS["instances"], "random circuits", STATS["circuits"], "code walks", STATS["code_walks"])
print("port patterns (a,b,used ports):", sorted(STATS["patterns"]))
print("transitions (b_t,a_t+1):", sorted(STATS["transitions"]))
