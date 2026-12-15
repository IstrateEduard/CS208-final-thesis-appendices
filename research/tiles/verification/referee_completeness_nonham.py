"""Spot check of the hardness DIRECTION: non-Hamiltonian cubic graphs must give unsolvable instances.
Uses the project's two exact solvers (exhaustive search and SAT). Run from the project root."""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
import networkx as nx
from tiles.game import solve, simulate
from tiles.satsolver import solve_sat
from tiles.reduction_v2 import build_instance

def run(name, G, which):
    G = nx.convert_node_labels_to_integers(G)
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    inst = build_instance(G.number_of_nodes(), edges)
    t = time.time()
    if which == "sat":
        r = solve_sat(inst)
    else:
        try:
            r = solve(inst, node_limit=20_000_000)
        except RuntimeError as ex:
            print(name, which, "INCONCLUSIVE:", ex, f"{time.time()-t:.0f}s", flush=True); return
    if r is not None:
        assert simulate(inst, r)[0]
    print(f"{name}: cubic={all(d==3 for _,d in G.degree())} n={G.number_of_nodes()} tiles={inst.n} "
          f"solver={which} solvable={r is not None} {time.time()-t:.1f}s", flush=True)

# smallest bridged cubic graph (10 vertices): two copies of K4 with a subdivided edge... build explicitly
def bridged10():
    G = nx.Graph()
    # left: K4 on 0..3 minus edge 0-1, plus vertex 4 adjacent to 0,1 ; right: mirror on 5..9 ; bridge 4-9
    for base, hub in ((0, 4), (5, 9)):
        a, b, c, d = base, base + 1, base + 2, base + 3
        G.add_edges_from([(a, c), (a, d), (b, c), (b, d), (c, d), (hub, a), (hub, b)])
    G.add_edge(4, 9)
    return G

which = sys.argv[1]
G1 = bridged10(); assert all(d == 3 for _, d in G1.degree())
run("bridged cubic graph on 10 vertices (non-Hamiltonian)", G1, which)
run("Petersen graph (non-Hamiltonian)", nx.petersen_graph(), which)
run("K_{3,3} (Hamiltonian, control)", nx.complete_bipartite_graph(3, 3), which)
