"""Small statement-level checks of the note (Sections 2, 4, 5, 6.2)."""
import collections, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles_indep import Inst, replay, solve_plain
from reduction_indep import build, walk_from_trail, has_hamiltonian_cycle
import itertools

# Section 5 / Theorem 1: parameters of I(G) for cubic G
for name, G in (("K4", nx.complete_graph(4)), ("K3,3", nx.complete_bipartite_graph(3, 3)),
                ("prism", nx.circular_ladder_graph(3)), ("Petersen", nx.petersen_graph()),
                ("cube", nx.hypercube_graph(3))):
    G = nx.convert_node_labels_to_integers(G)
    nodes = sorted(G.nodes()); edges = sorted(tuple(sorted(e)) for e in G.edges())
    tiles, names = build(nodes, edges); I = Inst(tiles)
    cnt = collections.Counter(f for t in tiles for f in t)
    print("%s: tiles=%d (3|V|=%d) size=%d (6|V|+4|E|=%d) feature multiplicities=%s tile sizes=%s "
          "sharing=%d distinct tiles=%s" % (
              name, len(tiles), 3 * len(nodes), I.size(), 6 * len(nodes) + 4 * len(edges),
              sorted(set(cnt.values())), sorted(set(len(t) for t in tiles)), I.sharing_number(),
              len(set(tiles)) == len(tiles)))

# Section 6.2: walk for a Hamiltonian cycle has exactly 5n moves and is accepted
for name, G, cyc in (("C5", nx.cycle_graph(5), [0, 1, 2, 3, 4]),
                     ("K4", nx.complete_graph(4), [0, 1, 2, 3]),
                     ("cube", nx.convert_node_labels_to_integers(nx.hypercube_graph(3)), None),
                     ("Petersen", nx.petersen_graph(), None)):
    nodes = sorted(G.nodes()); edges = sorted(tuple(sorted(e)) for e in G.edges())
    tiles, names = build(nodes, edges); I = Inst(tiles)
    if cyc is None:
        es = set(frozenset(e) for e in edges); cyc = None
        for perm in itertools.permutations(nodes[1:]):
            c = [nodes[0]] + list(perm)
            if all(frozenset((c[i], c[(i + 1) % len(c)])) in es for i in range(len(c))):
                cyc = c; break
    if cyc is None:
        print("%s: no Hamiltonian cycle (expected for Petersen)" % name); continue
    w = walk_from_trail(nodes, names, cyc)
    print("%s: 6.2 walk moves=%d (5n=%d) referee=%s" % (name, len(w) - 1, 5 * len(nodes), replay(I, w)[:2]))

# Section 4 remark, 'the other way round': S Eulerian / solvable, structure graph has
# no Eulerian trail (four tiles of odd size).
ex = [{"p", "q1", "q2"}, {"p", "r1", "r2"}, {"s", "r1", "r2"}, {"s", "q1", "q2"}]
I = Inst(ex); s = solve_plain(I)
print("other-way-round example", [sorted(t) for t in ex], "solvable:", s is not None,
      "walk:", s, "tile sizes (structure-graph degrees):", [len(t) for t in ex])

# atlas counts quoted in Section 7
c = collections.Counter(G.number_of_nodes() for G in graph_atlas_g()
                        if G.number_of_nodes() >= 2 and nx.is_connected(G))
print("connected graphs by order:", sorted(c.items()), " 2..5 total:", sum(c[k] for k in (2, 3, 4, 5)))
