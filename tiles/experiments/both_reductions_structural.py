"""Experiment E3: both reductions on many graphs, using the structural SAT check.

For each graph G (maximum degree <= 3) and each construction
    share4 = tiles/reduction_v2.py   (3 tiles per vertex, sharing number <= 4)
    share2 = tiles/reduction_share2.py (15 tiles per vertex, sharing number 2)
we compute
    ham       : does G have a Hamiltonian cycle (brute force)
    feasible  : does ANY choice of partner matchings pass the parity + connectivity
                test (tiles/static_sat.py).  feasible = False PROVES unsolvable.
    replay    : if ham, the explicit winning walk is replayed by the referee
                (share2: 3 different random Euler circuits after the first lap).
Agreement means:  ham  <=>  feasible,  and every replay is accepted.

Graph sources: every connected graph with 3..7 vertices and max degree <= 3
(networkx atlas); named cubic graphs; connected cubic graphs on 8, 10, 12 vertices found
by random sampling and reduced up to isomorphism; cubic graphs with a bridge.

usage: python3 tiles/experiments/both_reductions_structural.py [samples=3000]
"""
import os, sys, time, random
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles.game import simulate
from tiles.static_sat import static_feasible
from tiles.reduction import hamiltonian_cycle
from tiles import reduction_v2, reduction_share2

SAMPLES = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
rng = random.Random(2026)
t0 = time.time()
tot = bad = n_ham = 0


def run(label, G):
    global tot, bad, n_ham
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    ham = hamiltonian_cycle(n, edges)
    row = []
    good = True
    # share4
    inst4 = reduction_v2.build_instance(n, edges)
    f4 = static_feasible(inst4) is not None
    r4 = "-"
    if ham is not None:
        ok, msg = simulate(inst4, reduction_v2.solution_from_closed_trail(ham))
        r4 = "ok" if ok else "FAIL:" + msg
        good &= ok
    good &= (f4 == (ham is not None))
    # share2
    inst2, index = reduction_share2.build(n, edges)
    f2 = static_feasible(inst2) is not None
    r2 = "-"
    if ham is not None:
        oks = []
        for _ in range(3):
            ok, msg = simulate(inst2, reduction_share2.solution_from_cycle(n, edges, ham, index, rng))
            oks.append(ok)
        r2 = "ok" if all(oks) else "FAIL"
        good &= all(oks)
    good &= (f2 == (ham is not None))
    tot += 1
    bad += (not good)
    n_ham += (ham is not None)
    print(f"{label:28s} n={n:2d} m={len(edges):2d} ham={str(ham is not None):5s} | "
          f"share4: tiles={inst4.n:3d} share={inst4.sharing_number()} feasible={str(f4):5s} replay={r4:3s} | "
          f"share2: tiles={inst2.n:3d} share={inst2.sharing_number()} feasible={str(f2):5s} replay={r2:3s} | "
          f"{'OK' if good else 'MISMATCH'}", flush=True)


# 1. every connected graph with 3..7 vertices and max degree <= 3
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if 3 <= n <= 7 and nx.is_connected(G) and max(d for _, d in G.degree()) <= 3:
        run(f"atlas#{G.name}", G)

# 2. named cubic graphs
named = {
    "K4": nx.complete_graph(4), "K3,3": nx.complete_bipartite_graph(3, 3), "prism": nx.circular_ladder_graph(3),
    "cube": nx.cubical_graph(), "petersen": nx.petersen_graph(), "heawood": nx.heawood_graph(),
    "moebius-kantor": nx.moebius_kantor_graph(), "pappus": nx.pappus_graph(), "frucht": nx.frucht_graph(),
    "dodecahedron": nx.dodecahedral_graph(), "desargues": nx.desargues_graph(),
    "truncated-tetrahedron": nx.truncated_tetrahedron_graph(),
}
for name, G in named.items():
    run(name, G)

# 3. connected cubic graphs on 8, 10, 12 vertices, by sampling, up to isomorphism
for n in (8, 10, 12):
    classes = []
    for s in range(SAMPLES):
        G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        if not nx.is_connected(G):
            continue
        h = nx.weisfeiler_lehman_graph_hash(G)
        if any(h == h2 and nx.is_isomorphic(G, G2) for h2, G2 in classes):
            continue
        classes.append((h, G))
    print(f"# cubic connected graphs on {n} vertices found by sampling: {len(classes)} isomorphism classes", flush=True)
    for k, (_, G) in enumerate(classes):
        run(f"cubic{n}#{k}", G)

# 4. cubic graphs with a bridge (never Hamiltonian): two copies of K4 with a subdivided edge, joined
def bridged(extra):
    G = nx.Graph()
    def half(off):
        H = nx.complete_graph(4)
        H = nx.relabel_nodes(H, {i: off + i for i in range(4)})
        H.remove_edge(off, off + 1)
        H.add_edge(off, off + 4); H.add_edge(off + 4, off + 1)
        return H, off + 4
    H1, a = half(0)
    H2, b = half(10)
    G.update(H1); G.update(H2)
    if extra == 0:
        G.add_edge(a, b)
    else:  # put a triangle-free cubic piece in the middle of the bridge: a - K4minus-edge ... - b
        G.add_edge(a, 20); G.add_edge(b, 21)
        G.add_edges_from([(20, 22), (20, 23), (21, 22), (21, 23), (22, 23)])
    return G
run("bridged-10", bridged(0))
run("bridged-14", bridged(1))

print(f"\ngraphs: {tot}   Hamiltonian: {n_ham}   non-Hamiltonian: {tot-n_ham}   mismatches: {bad}   time: {time.time()-t0:.1f}s")
