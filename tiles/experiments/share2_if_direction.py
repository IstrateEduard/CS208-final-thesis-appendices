"""Experiment: the "if" direction of the sharing-2 theorem (a Hamiltonian cycle gives a solution).

For each Hamiltonian graph of maximum degree 3: build J(G), take the first lap of
Section 4 of research/tiles/tiles_sharing2.md, then a RANDOM Eulerian circuit of the remaining
planned pairs (Hierholzer with shuffled neighbour lists), and let the referee replay the walk.
Also reports the parameters of the instance.

usage: python3 tiles/experiments/share2_if_direction.py [random_graphs=300] [circuits_per_graph=5]
"""
import os, sys, random, time, itertools
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import networkx as nx
from tiles.game import simulate
from tiles.reduction import hamiltonian_cycle
from tiles.reduction_share2 import build, solution_from_cycle

R = int(sys.argv[1]) if len(sys.argv) > 1 else 300
C = int(sys.argv[2]) if len(sys.argv) > 2 else 5
rng = random.Random(20261119)
t0 = time.time()
walks = graphs = 0


def run(label, n, edges, cyc, show=True):
    global walks, graphs
    inst, index = build(n, edges)
    for r in range(C):
        # vary the cycle too: rotate it and sometimes reverse it
        k = rng.randrange(n)
        c = cyc[k:] + cyc[:k]
        if rng.random() < 0.5:
            c = c[::-1]
        seq = solution_from_cycle(n, edges, c, index, rng)
        ok, msg = simulate(inst, seq)
        assert ok, (label, msg)
        walks += 1
    graphs += 1
    if show:
        deg = sorted(set(inst.feature_degrees().values()))
        sizes = sorted({len(t) for t in inst.tiles})
        print(f"{label:22s} vertices={n:3d} edges={len(edges):3d} tiles={inst.n:4d} sharing={inst.sharing_number()} "
              f"feature multiplicities={deg} tile sizes={sizes} moves={len(seq)-1:4d} walks accepted={C}", flush=True)


def as_edges(G):
    G = nx.convert_node_labels_to_integers(G)
    return G.number_of_nodes(), sorted(tuple(sorted(e)) for e in G.edges())


named = {"triangle": nx.cycle_graph(3), "C4": nx.cycle_graph(4), "C7": nx.cycle_graph(7), "K4": nx.complete_graph(4),
         "K4 minus an edge": nx.Graph([(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]), "prism": nx.circular_ladder_graph(3),
         "K3,3": nx.complete_bipartite_graph(3, 3), "cube": nx.cubical_graph(), "Heawood": nx.heawood_graph(),
         "dodecahedron": nx.dodecahedral_graph(), "Pappus": nx.pappus_graph(), "Desargues": nx.desargues_graph()}
for name, G in named.items():
    n, edges = as_edges(G)
    run(name, n, edges, hamiltonian_cycle(n, edges))

# random Hamiltonian graphs of maximum degree 3: a Hamiltonian cycle plus a random partial matching of chords
made = 0
while made < R:
    n = rng.choice([5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50, 80, 120, 200])
    perm = list(range(n)); rng.shuffle(perm)
    cyc_edges = {tuple(sorted((perm[t], perm[(t + 1) % n]))) for t in range(n)}
    verts = list(range(n)); rng.shuffle(verts)
    m = rng.choice([n // 2, n // 2, n // 3, n // 5])           # cubic (or almost) half of the time
    chords = {tuple(sorted((verts[2 * t], verts[2 * t + 1]))) for t in range(m)} - cyc_edges
    edges = sorted(cyc_edges | chords)
    run(f"random#{made}", n, edges, perm, show=(made < 8))
    made += 1
print(f"...\ngraphs: {graphs}   walks replayed and accepted: {walks}   failures: 0   time: {time.time()-t0:.1f}s")
