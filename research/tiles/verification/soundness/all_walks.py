"""Enumerate EVERY teleport-free winning walk of I(G) for a few small solvable graphs and test all claims of
Section 6.1 on each walk (not just on one walk per graph)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
sys.setrecursionlimit(10000)
def all_walks(tiles, cap):
    n = len(tiles); dead = set(); out = []
    def dfs(pos, live, path):
        """returns True iff at least one winning completion exists"""
        if len(out) >= cap: return True
        if not any(live):
            out.append(list(path)); return True
        key = (pos, tuple(live))
        if key in dead: return False
        found = False
        for b in range(n):
            if b == pos: continue
            c = live[pos] & live[b]
            if not c: continue
            nl = list(live); nl[pos] = live[pos] - c; nl[b] = live[b] - c
            path.append(b)
            if dfs(b, nl, path): found = True
            path.pop()
        if not found: dead.add(key)
        return found
    for s in range(n):
        dfs(s, [frozenset(t) for t in tiles], [s])
    return out
graphs = {"C3": (3, [(0,1),(1,2),(0,2)]), "C4": (4, [(0,1),(1,2),(2,3),(0,3)]),
          "K4 minus an edge": (4, [(0,1),(1,2),(2,3),(0,3),(0,2)]), "K4": (4, [(0,1),(1,2),(2,3),(0,3),(0,2),(1,3)]),
          "C5": (5, [(0,1),(1,2),(2,3),(3,4),(0,4)]), "bowtie": (5, [(0,1),(1,2),(0,2),(2,3),(3,4),(2,4)])}
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
for name, (n, edges) in graphs.items():
    ws = all_walks(build(n, edges), CAP)
    Hs = set(); closed = 0
    for w in ws:
        H = check_61_claims(n, edges, w)
        Hs.add(tuple(sorted(H))); closed += (w[0] == w[-1])
    print(f"{name}: winning walks enumerated={len(ws)}{' (cap reached)' if len(ws) >= CAP else ' (ALL)'}; closed walks (start tile = end tile)={closed}; "
          f"all 6.1 claims hold on every walk; distinct active sets H={len(Hs)}; lengths={sorted(set(len(w)-1 for w in ws))}", flush=True)
