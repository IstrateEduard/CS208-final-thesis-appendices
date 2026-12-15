"""T8: tiles.reduction.hamiltonian_cycle (used for the 'ham' column of the evidence file) against my
own enumeration, on every connected graph with 3..7 vertices and max degree <= 3 and some cubic graphs.
Also writes one fully explicit example walk (K3) for human inspection."""
import random, sys
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
import checks, myref
from checks import ham_cycles, check
from tiles.reduction import hamiltonian_cycle
rng = random.Random(66)
gs = [g for g in graph_atlas_g() if 3 <= g.number_of_nodes() <= 7 and nx.is_connected(g) and max(d for _, d in g.degree()) <= 3]
gs += [nx.random_regular_graph(3, n, seed=rng.randrange(10**9)) for n in (8, 10, 12) for _ in range(40)] + [nx.petersen_graph()]
dis = 0; ham = 0
for g in gs:
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    mine = len(ham_cycles(n, edges)) > 0
    c = hamiltonian_cycle(n, edges)
    if c is not None:
        es = set(edges)
        assert sorted(c) == list(range(n)) and all(tuple(sorted((c[t], c[(t+1) % n]))) in es for t in range(n))
    dis += (mine != (c is not None)); ham += mine
print(f"T8 hamiltonian_cycle vs my enumeration: {len(gs)} graphs, {ham} Hamiltonian, disagreements {dis}")
n, edges, cyc = 3, [(0, 1), (0, 2), (1, 2)], [0, 1, 2]
T, labels, lap, rest = check(n, edges, cyc, rng=rng)
circ = myref.fleury_random(rest, lap[-1], rng)
seq = lap + circ[1:]
ok, msg, deleted = myref.play(T, seq)
nm = lambda t: f"{t[0]}_{''.join(map(str, t[2:]))}(v{t[1]})"
with open("example_K3_walk.txt", "w") as fh:
    fh.write(f"K3, cycle 0-1-2, ports = sorted neighbour order. accepted by referee: {ok}\n")
    fh.write("first lap: " + " -> ".join(nm(t) for t in lap) + "\n")
    for k in range(1, len(seq)):
        fh.write(f"{k:3d}. {nm(seq[k-1])} -> {nm(seq[k])}   deletes {sorted(deleted[k-1])}\n")
print("example walk written:", ok, len(seq) - 1, "moves")
