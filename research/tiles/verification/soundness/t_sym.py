"""Cross-check tsolve5 (symmetry reduction) against the plain unpruned solver tsolve (mode 0)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
import subprocess
from networkx.generators.atlas import graph_atlas_g
def c5(tiles, prune, sym, maxs=0):
    inp = f"{len(tiles)}\n" + "\n".join(f"{len(t)} " + " ".join(map(str, t)) for t in tiles) + "\n"
    r = subprocess.run([os.path.join(HERE, "tsolve5"), str(prune), str(maxs), str(sym)], input=inp, capture_output=True, text=True)
    lines = r.stdout.strip().split("\n"); st = int(lines[-1].split("=")[1])
    if lines[0].startswith("SOLVABLE"):
        seq = list(map(int, lines[0].split()[1:])); assert referee(tiles, seq), ("invalid walk", seq); return seq, st
    assert lines[0] == "UNSOLVABLE", r.stdout + r.stderr
    return None, st
ng = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 2 or n > 5: continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    t = build(n, edges)
    a, sa = csolve(t, 0)
    res = [c5(t, pr, sy) for pr in (0, 2) for sy in (0, 1)]
    assert all((r[0] is None) == (a is None) for r in res), edges
    ng += 1
    if sa > 500000: print(n, len(edges), "solvable" if a else "unsolvable", "states plain", sa, "| tsolve5 (prune,sym)=(0,0),(0,1),(2,0),(2,1):", [r[1] for r in res], flush=True)
print("I(G), all graphs n<=5:", ng, "all modes agree; every returned walk passed the referee")
