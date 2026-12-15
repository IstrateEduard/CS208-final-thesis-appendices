"""Cross-check my SAT model against (a) plain enumeration, (b) raw brute force over game states,
on random small instances with features on 2 or 4 tiles.
Expected: SAT feasible <=> enumeration count > 0;  brute-force solvable => SAT feasible."""
import random, sys
from engine import Inst, brute
from structural import feasible, enumerate_exhaustive

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 400
stats = dict(n=0, solv=0, feas=0, feas_not_solv=0, bad=0)
examples = []
for it in range(N):
    nt = random.randint(3, 7)
    nf = random.randint(2, 7)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        k = random.choice([2, 2, 4]) if nt >= 4 else 2
        for i in random.sample(range(nt), k):
            tiles[i].add("f%d" % f)
    inst = Inst(tiles)
    ans, w, st = brute(inst, time_limit=20)
    if ans is None:
        continue
    fe, asg, cuts = feasible(inst)
    cnt = enumerate_exhaustive(inst, limit=200000)
    stats["n"] += 1
    stats["solv"] += bool(ans); stats["feas"] += bool(fe)
    if cnt is not None and (cnt > 0) != fe:
        stats["bad"] += 1; print("SAT vs enumeration MISMATCH", tiles)
    if ans and not fe:
        stats["bad"] += 1; print("solvable but infeasible (Facts 1-3 violated?!)", tiles)
    if fe and not ans:
        stats["feas_not_solv"] += 1
        if len(examples) < 3:
            examples.append([sorted(t) for t in tiles])
print(stats)
for e in examples:
    print("feasible-but-unsolvable example:", e)
