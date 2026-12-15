"""(a) Section 1 table of common features, checked on the built instance.
(b) random connected graphs with max degree <= 3 on 8..14 vertices: feasible(SAT) vs Hamiltonian, walks."""
import random, re, sys
import networkx as nx
from engine import referee
from builder import build
from structural import feasible
from walk import is_hamiltonian, ham_cycles, build_walk

G = nx.complete_graph(4)
inst, idx, ports = build(G)
rev = {i: k for k, i in idx.items()}
IJ = [(1, 2), (1, 3), (2, 3)]
expected = {}   # (tileA, tileB) within gadget -> set of feature kinds
def put(a, b, fs):
    expected[frozenset((a, b))] = set(fs)
for k in (1, 2, 3):
    put("P%d" % k, "Q%d" % k, {"h", "x"}); put("P%d" % k, "Z%d" % k, {"z"}); put("Q%d" % k, "Z%d" % k, {"z'"})
for (i, j) in IJ:
    U, W, Pi, Pj, Qi, Qj = "U%d%d" % (i, j), "W%d%d" % (i, j), "P%d" % i, "P%d" % j, "Q%d" % i, "Q%d" % j
    put(Pi, U, {"pu", "al"}); put(U, Pj, {"up", "be"}); put(Qi, W, {"qw", "be"}); put(W, Qj, {"wq", "al"})
    put(U, W, {"al", "be"}); put(Pi, W, {"al"}); put(Pi, Qj, {"al"}); put(U, Qj, {"al"})
    put(U, Qi, {"be"}); put(Pj, W, {"be"}); put(Pj, Qi, {"be"})
bad = 0; npairs = 0
for a in range(inst.n):
    for b in range(a):
        com = inst.tiles[a] & inst.tiles[b]
        (va, ta), (vb, tb) = rev[a], rev[b]
        kinds = {f[0] for f in com}
        if va == vb:
            exp = expected.get(frozenset((ta, tb)), set())
            if kinds != exp or len(com) != len(exp):
                bad += 1; print("TABLE MISMATCH", ta, tb, com)
        else:
            # only x_e, between port tiles of the edge va-vb
            okpair = ta in ("P%d" % ports[va][vb], "Q%d" % ports[va][vb]) and tb in ("P%d" % ports[vb][va], "Q%d" % ports[vb][va])
            if (kinds != ({"x"} if okpair else set())) or len(com) > 1:
                bad += 1; print("TABLE MISMATCH (external)", rev[a], rev[b], com)
        npairs += bool(com)
print("Section 1 table on J(K4): %d sharing pairs, %d mismatches with the table" % (npairs, bad))

rng = random.Random(11)
rows = ham_n = non_n = mism = walks = walks_ok = 0
seen = set()
while rows < 300:
    n = rng.randint(8, 14)
    kind = rng.random()
    if kind < 0.35 and n % 2 == 0:
        G = nx.random_regular_graph(3, n, seed=rng.randint(0, 10**9))
    else:
        # random subcubic connected graph: random spanning tree with max degree 3 + extra edges
        G = nx.Graph(); G.add_node(0)
        for v in range(1, n):
            cand = [u for u in G if G.degree(u) < 3]
            G.add_edge(v, rng.choice(cand))
        extra = rng.randint(n // 2, n)
        for _ in range(extra * 5):
            u, v = rng.sample(range(n), 2)
            if not G.has_edge(u, v) and G.degree(u) < 3 and G.degree(v) < 3:
                G.add_edge(u, v)
    if not nx.is_connected(G):
        continue
    ham = is_hamiltonian(G)
    # balance: keep at most 150 Hamiltonian
    if ham and ham_n >= 150:
        continue
    inst, idx, ports = build(G)
    fe, asg, cuts = feasible(inst)
    rows += 1; ham_n += ham; non_n += (not ham)
    if fe != ham:
        mism += 1; print("MISMATCH", sorted(G.edges()), ham, fe)
    if ham:
        cyc = ham_cycles(G)[0]
        for rep in range(2):
            w, msg = build_walk(G, idx, ports, cyc, rng if rep else None)
            walks += 1
            if w is not None and referee(inst, w)[0]:
                walks_ok += 1
            else:
                mism += 1; print("WALK FAIL", sorted(G.edges()), cyc, msg)
print("random connected max-degree-3 graphs, 8..14 vertices: %d graphs (%d Hamiltonian, %d not), mismatches=%d, walks ok %d/%d"
      % (rows, ham_n, non_n, mism, walks_ok, walks))
