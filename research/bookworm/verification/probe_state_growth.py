"""How large do the sets R_i of Section 4.4 get on instances that are NOT random erasures
of a correct addition?  (The note reports 'never exceeded 16' for its scaling runs.)
Dense instances: every cell a blank of a random level, or a written digit with small
probability.  Only the algorithm is run (no brute force): this is a size probe, not a
correctness check.

usage: python3 probe_state_growth.py <seed>
"""
import sys, time, random
from ref_impl import Tower

rng = random.Random(int(sys.argv[1]))
for k in (2, 3, 4):
    for n in (2, 3, 4):
        for m in (10, 20, 40):
            worst = (0, 0, 0.0)
            for trial in range(6):
                pd = rng.choice([0.0, 0.1, 0.3])
                def cell():
                    return rng.randrange(n) if rng.random() < pd else -rng.randint(1, k)
                cols = [(cell(), cell(), cell()) for _ in range(m)] + [(0, 0, rng.choice([0, 1, -1, -k]))]
                t0 = time.time()
                tw = Tower(n, cols, k)
                ans = tw.decide()
                dt = time.time() - t0
                worst = max(worst, (tw.max_R, tw.steps, dt))
                if dt > 60:
                    break
            print("level %d, base %d, %2d columns, dense blanks: largest R_i %6d, step evaluations %8d, time %.2fs"
                  % (k, n, m, worst[0], worst[1], worst[2]), flush=True)
