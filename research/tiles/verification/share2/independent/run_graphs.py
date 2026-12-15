"""Main experiment: every connected graph with 3..NMAX vertices and max degree <= 3."""
import sys, random, time, itertools
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from engine import referee
from builder import build
from structural import feasible
from walk import ham_cycles, is_hamiltonian, build_walk

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
OUT = sys.argv[2] if len(sys.argv) > 2 else "results.txt"
EXTRA_PORTS = int(sys.argv[3]) if len(sys.argv) > 3 else 2   # extra random port numberings per graph
rng = random.Random(2026)


def random_ports(G, general):
    """general=False: random order, ports 1..deg (as in the note).
    general=True: any injective choice of ports from {1,2,3} (more than the note asks)."""
    p = {}
    for v in G:
        nb = list(G[v]); rng.shuffle(nb)
        ks = rng.sample([1, 2, 3], len(nb)) if general else list(range(1, len(nb) + 1))
        p[v] = dict(zip(nb, ks))
    return p


def test_graph(G, name, lines, port_variants):
    ham = is_hamiltonian(G)
    cycs = ham_cycles(G)
    assert ham == bool(cycs)
    mism = []
    for pv, ports in port_variants:
        inst, idx, ports = build(G, ports)
        assert inst.sharing_number() == 2
        t0 = time.time()
        fe, asg, cuts = feasible(inst)
        dt = time.time() - t0
        nwalk = nok = 0
        if ham:
            for cyc in cycs:
                for orient in (cyc, [cyc[0]] + cyc[:0:-1]):
                    for rot in range(len(orient)):
                        c = orient[rot:] + orient[:rot]
                        for rep in range(2):
                            w, msg = build_walk(G, idx, ports, c, rng if rep else None)
                            nwalk += 1
                            if w is None:
                                mism.append("%s ports=%s cycle=%s: walk construction failed: %s" % (name, pv, c, msg))
                                continue
                            ok, msg = referee(inst, w)
                            if ok:
                                nok += 1
                            else:
                                mism.append("%s ports=%s cycle=%s: referee rejects: %s" % (name, pv, c, msg))
        line = "%-22s n=%d m=%d degs=%s ports=%-8s hamiltonian=%-5s feasible=%-5s cuts=%d sat_time=%.2fs walks_ok=%d/%d %s" % (
            name, G.number_of_nodes(), G.number_of_edges(), "".join(map(str, sorted(d for _, d in G.degree()))),
            pv, ham, fe, cuts, dt, nok, nwalk, "OK" if (fe == ham and nok == nwalk) else "MISMATCH")
        lines.append(line); print(line, flush=True)
        if fe != ham:
            mism.append("%s ports=%s edges=%s: hamiltonian=%s but feasible=%s; ports=%s; assignment=%s" % (
                name, pv, sorted(G.edges()), ham, fe, ports,
                None if asg is None else {str(f): [(inst.names[a], inst.names[b]) for a, b in m] for f, m in asg.items() if len(m) > 1}))
    return ham, mism


if __name__ == "__main__":
    lines = []; allm = []
    cnt = {"graphs": 0, "ham": 0, "nonham": 0}
    for gi, G in enumerate(graph_atlas_g()):
        n = G.number_of_nodes()
        if n < 3 or n > NMAX or not nx.is_connected(G) or max(d for _, d in G.degree()) > 3:
            continue
        variants = [("default", None)]
        for r in range(EXTRA_PORTS):
            variants.append(("rand%d" % r, random_ports(G, general=False)))
        variants.append(("general", random_ports(G, general=True)))
        ham, mism = test_graph(G, "atlas#%d" % gi, lines, variants)
        cnt["graphs"] += 1; cnt["ham" if ham else "nonham"] += 1
        allm += mism
    summary = "SUMMARY: graphs=%d hamiltonian=%d non-hamiltonian=%d rows=%d mismatches=%d" % (
        cnt["graphs"], cnt["ham"], cnt["nonham"], len(lines), len(allm))
    print(summary)
    with open(OUT, "w") as f:
        f.write("# Independent check of Theorem 5 (tiles_sharing2.md). One row per graph and port numbering.\n")
        f.write("# feasible = a partner structure passing parity (<=2 odd tiles) and connectivity exists (Facts 1-3 only, SAT).\n")
        f.write("# walks_ok = Section 4 walks (every Hamiltonian cycle, both directions, every start vertex, 2 Euler circuits) accepted by my referee.\n")
        f.write("# ports: default = sorted neighbour order; randK = random order, ports 1..deg; general = random injective ports from {1,2,3}.\n")
        for l in lines:
            f.write(l + "\n")
        f.write(summary + "\n")
        for m in allm:
            f.write("MISMATCH: " + m + "\n")
