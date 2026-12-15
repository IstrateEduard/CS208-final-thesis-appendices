"""Round-2 referee: replay the instance stream of `bookworm/experiments/fast_crosscheck.py 10000 3`
(Parts 2 and 3; same generator code, same seed, same order of calls to the random generator;
the slow reference algorithms are NOT run, they do not consume random numbers) and record the
statistic max_pieces that bookworm.fast.solve_fast itself reports.  Question: is the sentence
of Section 5.4 "In the experiments no column needed more than 21 pieces" true of these runs?"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..")))
from bookworm.restoration import make, D, B, blanks
from bookworm.fast import solve_fast

N = 10000
rng = random.Random(3)

def random_instance(k, bases, max_m, planted):      # copied verbatim from fast_crosscheck.py
    base = rng.choice(bases)
    m = rng.randint(1, max_m)
    p_digit = rng.choice([0.3, 0.5, 0.7])
    if planted:
        a = [rng.randrange(base) for _ in range(m)]
        b = [rng.randrange(base) for _ in range(m)]
        cols, carry = [], 0
        for i in range(m):
            total = a[i] + b[i] + carry
            digits = (a[i], b[i], total % base)
            carry = total // base
            cols.append(tuple(D(v) if rng.random() < p_digit else B(rng.randint(1, k)) for v in digits))
        top = D(carry) if rng.random() < 0.7 else B(rng.randint(1, k))
        return make(base, cols, top)
    def cell(limit):
        return D(rng.randrange(limit)) if rng.random() < p_digit else B(rng.randint(1, k))
    cols = [(cell(base), cell(base), cell(base)) for _ in range(m)]
    r = rng.random()
    top = D(0) if r < 0.4 else D(1) if r < 0.6 else cell(base)
    return make(base, cols, top)

yes_counts = []
for part, bases, max_m in (("Part 2", [2, 2, 3, 3, 4, 5, 10], 4), ("Part 3", list(range(11, 61)), 6)):
    for k in (1, 2, 3, 4):
        if part == "Part 2":
            target = N if k < 4 else N // 4
        else:
            target = min(N // 2, 1500) if k < 4 else min(N // 8, 400)
        done = yes = over = 0; mx = 0; widest = 0; example = None; bases_seen = set()
        while done < target:
            inst = random_instance(k, bases, max_m, planted=(done % 2 == 0))
            if part == "Part 2" and inst[0] ** len(blanks(inst)) > 60000:
                continue
            st = {}
            got, w = solve_fast(inst, k, st)
            done += 1; yes += got
            bases_seen.add(inst[0])
            mx = max(mx, st["max_pieces"]); widest = max(widest, st["widest_reachable_set"])
            if st["max_pieces"] > 21:
                over += 1
                if example is None:
                    example = inst
        print("%s, level %d: %d instances (%d yes by solve_fast); largest max_pieces %d; instances with a column of more than 21 pieces: %d; widest set R_i: %d; bases used: %s"
              % (part, k, done, yes, mx, over, widest, sorted(bases_seen) if len(bases_seen) < 12 else "%d..%d" % (min(bases_seen), max(bases_seen))))
        if example:
            print("      first such instance:", example)
