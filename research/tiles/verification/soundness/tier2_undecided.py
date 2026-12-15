"""Tier 2 (all 3^m partner matchings) on the 7-vertex graphs that the rules-only search left undecided."""
import re, sys, os, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from run_tier2_fn import run
und = []
for l in open("out/conn_n7_mge11_sym_prune2.txt"):
    m = re.match(r"atlas#(\d+) n=7 m=(\d+) closed_trail=False solvable=LIMIT .* edges=(.*)$", l)
    if m: und.append((int(m.group(1)), ast.literal_eval(m.group(3))))
und.append((1213, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (4, 5)]))
und = sorted(set((i, tuple(e)) for i, e in und), key=lambda t: len(t[1]))
print("undecided graphs without spanning closed trail:", len(und), "by m:", sorted({len(e): sum(1 for _, x in und if len(x) == len(e)) for _, e in und}.items()), flush=True)
bad = 0
for idx, edges in und:
    a, e, v = run(7, list(edges))
    bad += (e > 0 or v > 0)
    print(f"atlas#{idx} m={len(edges)} matchings={a} euler_feasible={e} violating={v} {'OK (no matching gives an Euler-traversable P)' if e == 0 and v == 0 else 'PROBLEM'}", flush=True)
print("SUMMARY undecided graphs:", len(und), "problems:", bad)
