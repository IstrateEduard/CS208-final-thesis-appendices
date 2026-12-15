"""Step 4: independent solver vs tiles.game.solve (black box) on random
small instances.  usage: python3 crosscheck.py <N> <seed> <out_file>"""
import os, sys, random, time, collections
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
sys.path.insert(0, ROOT)
from tiles.game import Instance, solve as their_solve      # black box
from tiles_indep import Inst, replay, solve, solve_plain
from randinst import random_instance

N, seed, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
rng = random.Random(seed)
dis = 0; yes_me = yes_them = 0; bad_walk_them = 0; bad_walk_me = 0
sh = collections.Counter(); nt = collections.Counter(); nf = collections.Counter(); dups = 0
details = []
t0 = time.time()
for it in range(N):
    tiles = random_instance(rng)
    I = Inst(tiles)
    sh[I.sharing_number()] += 1; nt[I.n] += 1; nf[len(I.features)] += 1
    dups += len(set(tiles)) < len(tiles)
    mine = solve(I)
    plain = solve_plain(I)
    assert (mine is None) == (plain is None)
    theirs = their_solve(Instance([set(t) for t in tiles]))
    if mine is not None:
        yes_me += 1
        if not replay(I, mine)[0]:
            bad_walk_me += 1
    if theirs is not None:
        yes_them += 1
        ok, msg, _ = replay(I, list(theirs))
        if not ok:
            bad_walk_them += 1
            details.append("their walk rejected by my referee: tiles=%r walk=%r reason=%s" % (
                [sorted(t) for t in tiles], list(theirs), msg))
    if (mine is None) != (theirs is None):
        dis += 1
        details.append("YES/NO disagreement: tiles=%r mine=%r theirs=%r" % (
            [sorted(t) for t in tiles], mine, theirs))
with open(out, "a") as fh:
    fh.write("seed=%d N=%d  solvable(mine)=%d solvable(theirs)=%d  yes/no disagreements=%d  "
             "their walks rejected by my referee=%d  my walks rejected=%d  secs=%.1f\n" % (
                 seed, N, yes_me, yes_them, dis, bad_walk_them, bad_walk_me, time.time() - t0))
    fh.write("  tiles: %s\n  features: %s\n  sharing number: %s\n  instances with two equal tiles: %d\n" % (
        sorted(nt.items()), sorted(nf.items()), sorted(sh.items()), dups))
    for d in details:
        fh.write("  " + d + "\n")
print(open(out).read())
