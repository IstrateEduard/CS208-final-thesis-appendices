"""Tier 2: exhaustive check of the counting step of 6.1 (all 3^m partner matchings) on many graphs.
For each graph: number of matchings whose P is connected with <= 2 odd tiles, and how many of those have an H that
is NOT a connected spanning even subgraph (must be 0).  Also compares 'some matching is Euler-feasible' with
'G has a spanning closed trail'."""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import has_spanning_closed_trail, HERE
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
def run(n, edges):
    inp = f"{n} {len(edges)}\n" + "".join(f"{u} {v}\n" for u, v in edges)
    out = subprocess.run([os.path.join(HERE, "matchenum")], input=inp, capture_output=True, text=True).stdout.strip().split("\n")[-1]
    d = dict(kv.split("=") for kv in out.split())
    return int(d["assignments"]), int(d["euler_feasible_P"]), int(d["violating_6.1"])
named = {
 "Petersen": nx.petersen_graph(), "K3,3": nx.complete_bipartite_graph(3, 3), "prism": nx.circular_ladder_graph(3),
 "cube": nx.hypercube_graph(3), "Wagner(Moebius-Kantor-8)": nx.circulant_graph(8, [1, 4]),
 "K2,3": nx.complete_bipartite_graph(2, 3), "K1,3": nx.star_graph(3), "K4": nx.complete_graph(4), "K5": nx.complete_graph(5),
 "K2,4": nx.complete_bipartite_graph(2, 4), "K2,5": nx.complete_bipartite_graph(2, 5),
 "two triangles sharing a vertex (bowtie)": nx.Graph([(0,1),(1,2),(0,2),(2,3),(3,4),(2,4)]),
 "two triangles joined by a bridge": nx.Graph([(0,1),(1,2),(0,2),(2,3),(3,4),(4,5),(3,5)]),
 "smallest cubic graph with a bridge (10 vertices)": nx.Graph([(0,1),(0,2),(0,3),(1,2),(1,4),(2,4),(3,4)] and
      [(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(3,4)][:0] or
      [(0,1),(0,2),(1,3),(2,3),(1,4),(2,4),(3,4),(0,5),(5,6),(5,7),(6,8),(7,8),(6,9),(7,9),(8,9)]),
 "Herschel-like K3,4": nx.complete_bipartite_graph(3, 4),
}
tot = bad = mism = 0
for name, G in named.items():
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    a, e, v = run(n, edges)
    tr = has_spanning_closed_trail(n, edges) is not None
    tot += 1; bad += v > 0; mism += (e > 0) != tr
    print(f"{name}: n={n} m={len(edges)} degs={sorted(d for _, d in G.degree())} matchings={a} euler_feasible={e} violating={v} spanning_closed_trail={tr} {'OK' if (e>0)==tr and v==0 else 'PROBLEM'}", flush=True)
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for idx, G in enumerate(graph_atlas_g()):
    n = G.number_of_nodes(); m = G.number_of_edges()
    if n < 2 or m > MMAX: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    a, e, v = run(n, edges)
    tr = has_spanning_closed_trail(n, edges) is not None
    tot += 1; bad += v > 0; mism += (e > 0) != tr
    if v > 0 or (e > 0) != tr: print("PROBLEM atlas", idx, n, edges, a, e, v, tr, flush=True)
print(f"SUMMARY graphs={tot} graphs_with_violation={bad} feasibility_vs_trail_mismatches={mism} (atlas graphs with n<=7, m<={MMAX})")
