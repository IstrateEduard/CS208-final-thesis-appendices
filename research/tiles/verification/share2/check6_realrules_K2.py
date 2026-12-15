"""Check 6: real-rules exhaustive search on J(K2) (30 tiles, G has 2 vertices, no Hamiltonian cycle;
outside Theorem 5 as stated (>= 3 vertices) but covered by the 'only if' proof, which needs only |V| >= 2).
Uses the referee tiles.game.solve (rules only) on MY instance. Node-limited."""
import os, sys, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from tiles.game import Instance, solve
from my_gadget import build
feat, tiles, port = build(2, [(0, 1)])
names = sorted(tiles, key=repr)
inst = Instance([tiles[t] for t in names], [repr(t) for t in names])
st = {}
t0 = time.time()
try:
    r = solve(inst, node_limit=int(sys.argv[1]) if len(sys.argv) > 1 else 3_000_000, stats=st)
    print("J(K2): solvable =", r is not None, st, f"{time.time()-t0:.1f}s")
except RuntimeError as e:
    print("J(K2): UNDECIDED,", e, f"{time.time()-t0:.1f}s")
