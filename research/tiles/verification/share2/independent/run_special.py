"""Petersen, bridged cubic graphs and some further named graphs: SAT method (+ SAT-free method),
Hamiltonicity by my own brute force, walks for Hamiltonian ones."""
import sys, random, time
import networkx as nx
from engine import referee
from builder import build
from structural import feasible
from walk import ham_cycles, is_hamiltonian, build_walk
from gadget_enum import feasible_enum, gadget_internally_connected

rng = random.Random(7)


def bridged_cubic_10():
    # smallest cubic graph with a bridge (10 vertices): two copies of K4 with one edge subdivided,
    # the two subdivision vertices joined by the bridge
    G = nx.Graph()
    for off in (0, 5):
        K = [off + i for i in range(4)]
        for a in range(4):
            for b in range(a + 1, 4):
                if (a, b) != (0, 1):
                    G.add_edge(K[a], K[b])
        G.add_edge(K[0], off + 4); G.add_edge(K[1], off + 4)
    G.add_edge(4, 9)
    return G


def three_bridge_cubic_16():
    # cubic graph with a cut vertex whose 3 edges are bridges: centre joined to 3 copies of (K4 with a subdivided edge)
    G = nx.Graph()
    c = 0
    for q in range(3):
        off = 1 + 5 * q
        K = [off + i for i in range(4)]
        for a in range(4):
            for b in range(a + 1, 4):
                if (a, b) != (0, 1):
                    G.add_edge(K[a], K[b])
        G.add_edge(K[0], off + 4); G.add_edge(K[1], off + 4)
        G.add_edge(c, off + 4)
    return G


graphs = [
    ("petersen", nx.petersen_graph()),
    ("bridged_cubic_10", bridged_cubic_10()),
    ("three_bridge_cubic_16", three_bridge_cubic_16()),
    ("K4", nx.complete_graph(4)),
    ("K33", nx.complete_bipartite_graph(3, 3)),
    ("prism", nx.circular_ladder_graph(3)),
    ("cube", nx.hypercube_graph(3)),
    ("heawood", nx.heawood_graph()),
    ("flower_snark_J5(nonham)", None),
    ("theta_2_2_2 (K2,3, nonham)", nx.complete_bipartite_graph(2, 3)),
    ("path5", nx.path_graph(5)),
]
out = []
for name, G in graphs:
    if G is None:
        # flower snark J5
        G = nx.Graph(); n = 5
        for i in range(n):
            a, b, c, d = ("a", i), ("b", i), ("c", i), ("d", i)
            G.add_edges_from([(a, b), (a, c), (a, d)])
            G.add_edge(b, ("b", (i + 1) % n))
        for i in range(n - 1):
            G.add_edge(("c", i), ("c", i + 1)); G.add_edge(("d", i), ("d", i + 1))
        G.add_edge(("c", n - 1), ("d", 0)); G.add_edge(("d", n - 1), ("c", 0))
    G = nx.convert_node_labels_to_integers(G, ordering="sorted") if not all(isinstance(v, int) for v in G) else G
    assert nx.is_connected(G) and max(d for _, d in G.degree()) <= 3
    ham = is_hamiltonian(G)
    inst, idx, ports = build(G)
    t0 = time.time(); fe, asg, cuts = feasible(inst); dt = time.time() - t0
    fe2 = None
    if G.number_of_edges() <= 15:
        assert gadget_internally_connected(G)
        fe2 = feasible_enum(G)[0]
    nwalk = nok = 0
    if ham:
        cycs = ham_cycles(G)[:20]
        for cyc in cycs:
            for c in (cyc, cyc[::-1]):
                for rep in range(3):
                    w, msg = build_walk(G, idx, ports, c, rng if rep else None)
                    nwalk += 1
                    if w is not None and referee(inst, w)[0]:
                        nok += 1
    bridges = len(list(nx.bridges(G)))
    line = "%-28s n=%d m=%d bridges=%d tiles=%d hamiltonian=%-5s feasible(SAT)=%-5s cuts=%d t=%.2fs feasible(enum)=%-5s walks_ok=%d/%d %s" % (
        name, G.number_of_nodes(), G.number_of_edges(), bridges, inst.n, ham, fe, cuts, dt, fe2, nok, nwalk,
        "OK" if (fe == ham and fe2 in (None, ham) and nok == nwalk) else "MISMATCH")
    print(line, flush=True); out.append(line)
    open("results_special.txt", "w").write("\n".join(out) + "\n")
