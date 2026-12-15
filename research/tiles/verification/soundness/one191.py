import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from slib import *
edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (3, 4)]
t0 = time.time()
try:
    seq, st = csolve(build(6, edges), 2, 185000000, binary="tsolve5")
    print(f"atlas#191 n=6 m=11 (K5 + pendant vertex) closed_trail={has_spanning_closed_trail(6, edges) is not None} solvable={seq is not None} states={st} {time.time()-t0:.0f}s")
except RuntimeError as e:
    print("atlas#191 LIMIT at 185M states", str(e).replace("\n", " "), f"{time.time()-t0:.0f}s")
