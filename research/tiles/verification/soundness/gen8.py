"""Generate all connected graphs on 8 vertices with maximum degree <= 3, up to isomorphism, by adding one vertex to
every 7-vertex graph of the networkx atlas with max degree <= 3 (every 8-vertex subcubic graph arises this way)."""
import itertools, json, networkx as nx
from networkx.generators.atlas import graph_atlas_g
seen = {}
for G in graph_atlas_g():
    if G.number_of_nodes() != 7 or max((d for _, d in G.degree()), default=0) > 3: continue
    free = [v for v in G if G.degree(v) < 3]
    for k in range(1, 4):
        for S in itertools.combinations(free, k):
            H = G.copy(); H.add_node(7); H.add_edges_from((7, v) for v in S)
            if not nx.is_connected(H): continue
            h = nx.weisfeiler_lehman_graph_hash(H, iterations=4)
            if any(nx.is_isomorphic(H, K) for K in seen.get(h, [])): continue
            seen.setdefault(h, []).append(H)
out = []
for L in seen.values():
    for H in L:
        out.append(("sub8", 8, sorted(tuple(sorted(e)) for e in H.edges())))
out.sort(key=lambda t: (len(t[2]), t[2]))
json.dump(out, open("graphs_n8_subcubic_connected.json", "w"))
import collections
print("connected subcubic graphs on 8 vertices:", len(out), "by m:", sorted(collections.Counter(len(t[2]) for t in out).items()),
      "cubic:", sum(1 for t in out if len(t[2]) == 12))
