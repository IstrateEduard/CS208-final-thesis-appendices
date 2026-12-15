import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[4]))
from slib import *
from tiles.game import Instance
from tiles.satsolver import solve_sat
import networkx as nx
tests = {"K2": (2, [(0,1)]), "P3": (3, [(0,1),(1,2)]), "C3": (3, [(0,1),(1,2),(0,2)]), "K1,3": (4, [(0,1),(0,2),(0,3)]),
         "K2,3": (5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])}
for name, (n, edges) in tests.items():
    t0 = time.time()
    r = solve_sat(Instance(build(n, edges)))
    print(name, "SAT" if r is not None else "UNSAT", f"{time.time()-t0:.1f}s", flush=True)
    if r is not None: assert referee(build(n, edges), r)
