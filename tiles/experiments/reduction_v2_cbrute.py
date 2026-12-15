"""Experiment: the 3-tiles-per-vertex reduction, decided by the COMPILED search over game states.

Same question as reduction_v2_all_graphs.py (is I(G) solvable  <=>  G has a spanning closed
trail?) but with tiles/bruteforce.cpp, prune level 2 (rules, reachability, dead-end tiles), so
larger graphs can be exhausted:

  * every connected graph with 2..6 vertices (any degrees),
  * every connected graph with 7 vertices and maximum degree <= 3,
  * the Petersen graph and a 10-vertex cubic graph with a bridge (30 tiles, not Hamiltonian),
  * the cube and the Wagner graph (8 vertices, Hamiltonian).

usage: python3 tiles/experiments/reduction_v2_cbrute.py [seconds_per_graph=600] [part=all|small|n7|named] [prune_level=2]
(the three parts can be run side by side; "small" = atlas graphs with at most 6 vertices;
prune level 3 adds the local parity rule of tiles/bruteforce.cpp and is much faster on dense graphs)
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles.game import simulate
from tiles.cbrute import solve_c
from tiles.reduction import hamiltonian_cycle
from tiles.reduction_v2 import build_instance, spanning_closed_trail, solution_from_closed_trail

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 600
PART = sys.argv[2] if len(sys.argv) > 2 else "all"
LEVEL = int(sys.argv[3]) if len(sys.argv) > 3 else 2
t0 = time.time()
tot = mism = undecided = yes = 0


def run(label, G):
    global tot, mism, undecided, yes
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    maxdeg = max(d for _, d in G.degree())
    if maxdeg <= 3:
        ham = hamiltonian_cycle(n, edges)
        trail = ham
    else:
        trail = spanning_closed_trail(n, edges)
    inst = build_instance(n, edges)
    if trail is not None:
        ok, msg = simulate(inst, solution_from_closed_trail(trail))
        assert ok, ("explicit walk failed", edges, msg)
    ans, walk, info = solve_c(inst, LIMIT, 23, LEVEL)
    if ans is True:
        ok, msg = simulate(inst, walk)
        assert ok, msg
    tot += 1
    if ans is None:
        undecided += 1
        verdict = "UNDECIDED"
    else:
        good = ans == (trail is not None)
        mism += (not good)
        yes += ans
        verdict = "OK" if good else "MISMATCH"
    print(f"{label:14s} n={n:2d} m={len(edges):2d} maxdeg={maxdeg} tiles={inst.n:2d} closed_trail={str(trail is not None):5s} "
          f"search={str(ans):5s} {verdict:9s} [{info}]", flush=True)


for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 2 or not nx.is_connected(G):
        continue
    maxdeg = max(d for _, d in G.degree())
    if (n <= 6 and PART in ("all", "small")) or (n == 7 and maxdeg <= 3 and PART in ("all", "n7")):
        run(f"atlas#{G.name}", G)

bridged = nx.Graph()
for off in (0, 10):
    H = nx.complete_graph(4)
    H = nx.relabel_nodes(H, {i: off + i for i in range(4)})
    H.remove_edge(off, off + 1)
    H.add_edge(off, off + 4); H.add_edge(off + 4, off + 1)
    bridged.update(H)
bridged.add_edge(4, 14)
if PART in ("all", "named"):
    for name, G in [("cube", nx.cubical_graph()), ("Wagner", nx.circulant_graph(8, [1, 4])),
                    ("Petersen", nx.petersen_graph()), ("bridged-10", bridged)]:
        run(name, G)

print(f"\npart: {PART}   prune level: {LEVEL}   graphs: {tot}   decided: {tot-undecided}   solvable: {yes}   mismatches: {mism}   undecided (time limit {LIMIT:.0f}s): {undecided}   "
      f"time: {time.time()-t0:.1f}s")
