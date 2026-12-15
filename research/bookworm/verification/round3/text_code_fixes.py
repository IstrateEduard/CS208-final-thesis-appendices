"""Round 3, lens "text" (second attempt): are the three code defects of round 2 gone?
(1) the two crash instances (bases 2^1024+1 and 10^309); (2) a filling at level 1;
(3) running time linear in the number of columns for solve_fast (k = 3) and for
restoration.solve at k = 1 (after the author's change (1)).
usage: python3 -B research/bookworm/verification/round3/text_code_fixes.py
"""
import os, sys, time, random
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B, solve, is_valid, fill, brute_force
from bookworm.fast import solve_fast, exactly_one_fast

n = 2 ** 1024 + 1
inst = make(n, [(B(2), D(5), B(1)), (D(n - 1), B(1), B(3))], D(0))
print("base 2^1024+1, level 3, section-5 referee's crash instance:", solve_fast(inst, 3)[0])
n = 10 ** 309
inst = make(n, [(B(1), D(5), B(2)), (D(n - 1), B(2), D(0)), (B(2), B(1), B(3))], D(1))
ans, w = solve_fast(inst, 3)
print("base 10^309, level 3, audit's crash instance:", ans, "" if not ans else exactly_one_fast(fill(inst, w), 2))

rng = random.Random(5)
ok = tot = 0
for trial in range(3000):
    base = rng.choice([2, 3, 10, 61, 10 ** 18, 2 ** 1100 + 7])
    m = rng.randint(1, 8)
    a = [rng.randrange(base) for _ in range(m)]; b = [rng.randrange(base) for _ in range(m)]
    cols, carry = [], 0
    for i in range(m):
        t = a[i] + b[i] + carry
        cols.append(tuple(D(v) if rng.random() < 0.4 else B(1) for v in (a[i], b[i], t % base)))
        carry = t // base
    inst = make(base, cols, D(carry) if rng.random() < 0.6 else B(1))
    ans, w = solve_fast(inst, 1)
    tot += 1
    ok += bool(ans and w is not None and is_valid(inst, w))
print(f"level 1, erased additions: {ok} of {tot} get a valid filling from solve_fast")
# level 1, random cells (answer may be no): filling valid whenever yes, answer equals brute force for small ones
bad = yes = 0
for trial in range(3000):
    base = rng.choice([2, 3, 4, 5])
    m = rng.randint(1, 3)
    cell = lambda: D(rng.randrange(base)) if rng.random() < 0.5 else B(1)
    inst = make(base, [(cell(), cell(), cell()) for _ in range(m)], rng.choice([D(0), D(1), B(1)]))
    ans, w = solve_fast(inst, 1)
    truth = brute_force(inst, 1)
    yes += truth
    bad += (ans != truth) or (ans and not is_valid(inst, w)) or (not ans and w is not None)
print(f"level 1, random cells, bases 2-5: 3000 instances ({yes} yes), wrong answers or wrong fillings: {bad}")

for m in (8000, 16000, 32000, 64000):
    base = 10 ** 18
    cols = [(B(3), D(rng.randrange(base)), B(rng.randint(1, 2))) for _ in range(m)]
    t = time.time(); ans, w = solve_fast(make(base, cols, B(1)), 3); dt = time.time() - t
    print(f"solve_fast, base 10^18, level 3, {m} columns each with a level-3 blank: {dt:.2f} s = {1e6*dt/m:.0f} us/column, answer {ans}")
for m in (10000, 20000, 40000, 80000):
    inst = make(2, [(B(1), B(1), B(1))] * m, B(1))
    t = time.time(); ans, w = solve(inst, 1); dt = time.time() - t
    print(f"restoration.solve, level 1, base 2, all cells blank, {m} columns: {dt:.2f} s = {1e6*dt/m:.1f} us/column, filling valid {is_valid(inst, w)}")
