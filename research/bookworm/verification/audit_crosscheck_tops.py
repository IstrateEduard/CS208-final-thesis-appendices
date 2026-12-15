"""Evidence audit: which of the level-2 instances of evidence/bookworm/crosscheck.txt
("the 16204 instances whose top cell is a written digit") are inside the paper's model
(top cell alpha a written 0 or 1)?

The instance generator below is copied verbatim from bookworm/experiments/crosscheck.py
(random-cells mode, seed 1); the random stream is consumed exactly as in that script
(level 1 first, then level 2), so the same instances are regenerated.  Also reports which
bases the generator uses (the note's table says "bases 2 to 10").

usage: python3 -B audit_crosscheck_tops.py
"""
import os
import sys
import random
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B, blanks, brute_force, printed_level2   # noqa: E402

rng = random.Random(1)
PLANTED = False


def random_instance(k):                     # verbatim copy (non-planted branch kept)
    base = rng.choice([2, 2, 3, 3, 4, 5, 10])
    m = rng.randint(1, 4)
    p_digit = rng.choice([0.3, 0.5, 0.7])
    def cell(limit):
        if rng.random() < p_digit:
            return D(rng.randrange(limit))
        return B(rng.randint(1, k))
    cols = [(cell(base), cell(base), cell(base)) for _ in range(m)]
    r = rng.random()
    top = D(0) if r < 0.4 else D(1) if r < 0.6 else cell(base)
    return make(base, cols, top)


bases = Counter()
for k in (1, 2):
    done = 0
    written = written01 = written_ge2 = 0
    wrong = Counter()
    while done < 20000:
        inst = random_instance(k)
        nb = len(blanks(inst))
        if inst[0] ** nb > 60000:
            continue
        done += 1
        bases[inst[0]] += 1
        if k != 2:
            continue
        top = inst[2]
        if top[0] == "d":
            written += 1
            truth = brute_force(inst, 2)
            p = printed_level2(inst)
            if top[1] in (0, 1):
                written01 += 1
                if p != truth:
                    wrong[("top 0/1", "wrong yes" if p else "wrong no")] += 1
            else:
                written_ge2 += 1
                if p != truth:
                    wrong[("top >= 2", "wrong yes" if p else "wrong no")] += 1
                if truth:
                    wrong[("top >= 2", "TRUE ANSWER YES?!")] += 1
    if k == 2:
        print("level 2 (seed 1, random cells): top cell a written digit: %d; of these a written 0 or 1 "
              "(inside the paper's model): %d; a written digit >= 2 (outside the model, never solvable): %d"
              % (written, written01, written_ge2))
        print("printed algorithm errors:", dict(wrong))
        tot_wrong = sum(v for (a, b), v in wrong.items() if b.startswith("wrong"))
        print("error rate on 'written digit': %d/%d = %.2f%%;  on the paper's model (written 0/1): %d/%d = %.2f%%"
              % (tot_wrong, written, 100.0 * tot_wrong / written,
                 wrong[("top 0/1", "wrong yes")] + wrong[("top 0/1", "wrong no")], written01,
                 100.0 * (wrong[("top 0/1", "wrong yes")] + wrong[("top 0/1", "wrong no")]) / written01))
print("bases drawn in levels 1-2 (40000 instances):", dict(sorted(bases.items())))
