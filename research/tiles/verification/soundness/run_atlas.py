"""usage: run_atlas.py NMIN NMAX MAXDEG CONNECTED_ONLY(0/1) PRUNE(0/1) WORKERS [MAXSTATES]
For every graph in the networkx atlas with NMIN <= n <= NMAX (max degree <= MAXDEG):
decide solvability of I(G) with the C solver, compare with brute-force spanning closed trail,
and on every winning walk found re-check all claims of Section 6.1."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from multiprocessing import Pool
NMIN, NMAX, MAXDEG, CONN, PRUNE, W = map(int, sys.argv[1:7])
MAXS = int(sys.argv[7]) if len(sys.argv) > 7 else 0
BIN = sys.argv[8] if len(sys.argv) > 8 else "tsolve"
MMIN = int(sys.argv[9]) if len(sys.argv) > 9 else 0
MMAX = int(sys.argv[10]) if len(sys.argv) > 10 else 999
def job(a):
    idx, n, edges = a
    t0 = time.time()
    trail = has_spanning_closed_trail(n, edges)
    try:
        seq, st = csolve(build(n, edges), PRUNE, MAXS, binary=BIN)
    except RuntimeError as e:
        return (idx, n, edges, trail is not None, "LIMIT", 0, time.time() - t0, "")
    extra = ""
    if seq is not None:
        try:
            H = check_61_claims(n, edges, seq)
            extra = "6.1-claims-ok"
        except AssertionError as e:
            extra = "6.1-CLAIM-FAILED:" + str(e)
    return (idx, n, edges, trail is not None, seq is not None, st, time.time() - t0, extra)
if __name__ == "__main__":
    jobs = []
    for idx, G in enumerate(graph_atlas_g()):
        n = G.number_of_nodes()
        if n < NMIN or n > NMAX: continue
        if CONN and not nx.is_connected(G): continue
        if not (MMIN <= G.number_of_edges() <= MMAX): continue
        if n and max((d for _, d in G.degree()), default=0) > MAXDEG: continue
        jobs.append((idx, n, sorted(tuple(sorted(e)) for e in G.edges())))
    tot = mis = yes = lim = 0
    with Pool(W) as p:
        for idx, n, edges, tr, sol, st, dt, extra in p.imap_unordered(job, jobs):
            tot += 1
            if sol == "LIMIT":
                lim += 1; tag = "LIMIT"
            else:
                good = (tr == sol); mis += (not good); yes += bool(sol); tag = "OK" if good else "MISMATCH"
            if "FAILED" in extra: mis += 1
            print(f"atlas#{idx} n={n} m={len(edges)} closed_trail={tr} solvable={sol} {tag} states={st} {dt:.1f}s {extra} edges={edges}", flush=True)
    print(f"SUMMARY graphs={tot} solvable={yes} mismatches={mis} limit={lim} args={sys.argv[1:]}")
