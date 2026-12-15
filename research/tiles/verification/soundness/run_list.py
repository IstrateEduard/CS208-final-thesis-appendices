"""usage: run_list.py graphs.json PRUNE WORKERS MAXSTATES BINARY  -- like run_atlas.py but for a JSON list [(name, n, edges)]."""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
from multiprocessing import Pool
FILE, PRUNE, W, MAXS, BIN = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
def job(a):
    name, n, edges = a; edges = [tuple(e) for e in edges]
    t0 = time.time()
    trail = has_spanning_closed_trail(n, edges)
    try:
        seq, st = csolve(build(n, edges), PRUNE, MAXS, binary=BIN)
    except RuntimeError:
        return (name, n, edges, trail is not None, "LIMIT", 0, time.time() - t0, "")
    extra = ""
    if seq is not None:
        try:
            check_61_claims(n, edges, seq); extra = "6.1-claims-ok"
        except AssertionError as e:
            extra = "6.1-CLAIM-FAILED:" + str(e)
    return (name, n, edges, trail is not None, seq is not None, st, time.time() - t0, extra)
if __name__ == "__main__":
    jobs = json.load(open(FILE))
    tot = mis = yes = lim = 0
    with Pool(W) as p:
        for name, n, edges, tr, sol, st, dt, extra in p.imap_unordered(job, jobs):
            tot += 1
            if sol == "LIMIT": lim += 1; tag = "LIMIT"
            else:
                good = (tr == sol); mis += (not good); yes += bool(sol); tag = "OK" if good else "MISMATCH"
            if "FAILED" in extra: mis += 1
            print(f"{name} n={n} m={len(edges)} closed_trail={tr} solvable={sol} {tag} states={st} {dt:.1f}s {extra} edges={edges}", flush=True)
    print(f"SUMMARY graphs={tot} solvable={yes} mismatches={mis} limit={lim} args={sys.argv[1:]}")
