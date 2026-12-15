"""Round 4, check 4(a): what does check_instance refuse, and what gets through?
Run from the project root:  python3 -B research/bookworm/verification/round4/diff_check_instance.py
Nothing is written."""
import os, sys, itertools, random
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))))
from bookworm import restoration as R
from bookworm import fast as F
D, B, make = R.D, R.B, R.make

ENTRY = [("brute_force", lambda i, k: R.brute_force(i, k)),
         ("solve", lambda i, k: R.solve(i, k)),
         ("decide", lambda i, k: R.decide(i, k)),
         ("solve_fast", lambda i, k: F.solve_fast(i, k)),
         ("decide_fast", lambda i, k: F.decide_fast(i, k)),
         ("exactly_one_statement", lambda i, k: R.exactly_one_statement(i, k)),
         ("exactly_one_fast", lambda i, k: F.exactly_one_fast(i, k)),
         ("has_unique_solution", lambda i, k: R.has_unique_solution(i)),
         ("has_unique_solution_fast", lambda i, k: F.has_unique_solution_fast(i)),
         ("brute_exactly_one", lambda i, k: R.brute_exactly_one(i, k)),
         ("count_solutions", lambda i, k: R.count_solutions(i)),
         ("printed_level2", lambda i, k: R.printed_level2(i)),
         ("thesis_level2", lambda i, k: R.thesis_level2(i))]

def outcome(fn, inst, k):
    try:
        return repr(fn(inst, k))
    except Exception as e:
        return type(e).__name__

print("== A. malformed inputs: outcome per entry point (ValueError = refused as designed)")
cases = [
    ("blank of level 2, k = 1", make(10, [(B(2), D(1), D(1))]), 1),
    ("written digit 3 in base 2", make(2, [(D(3), D(3), D(0))], D(1)), 1),
    ("written digit -1", make(10, [(D(-1), D(1), D(0))]), 1),
    ("top digit = base", make(10, [(D(1), D(1), D(2))], D(10)), 1),
    ("top blank above k", make(10, [(D(1), D(1), D(2))], B(3)), 2),
    ("base 1", make(1, [(D(0), D(0), D(0))]), 1),
    ("base 10.0 (float)", make(10.0, [(D(1), D(1), D(2))]), 1),
    ("base True", make(True, [(D(0), D(0), D(0))]), 1),
    ("digit 1.0 (float)", make(10, [(D(1.0), D(1), D(2))]), 1),
    ("digit True (bool)", make(10, [(D(True), D(1), D(2))]), 1),
    ("level 0 blank", make(10, [(B(0), D(1), D(2))]), 1),
    ("k = 0", make(10, [(D(1), D(1), D(2))]), 0),
    ("k = 1.0", make(10, [(D(1), D(1), D(2))]), 1.0),
    ("column with 2 cells", make(10, [(D(1), D(1))]), 1),
    ("column with 4 cells", make(10, [(D(1), D(1), D(2), D(0))]), 1),
    ("cell is a LIST ['b', 1] (e.g. from JSON)", (10, ((["b", 1], D(1), D(3)),), D(0)), 1),
    ("cell is a LIST ['d', 1]", (10, ((["d", 1], D(1), D(2)),), D(0)), 1),
    ("top is a LIST ['b', 1]", (10, ((D(1), D(1), D(2)),), ["b", 1]), 1),
    ("cell ('b', 1, 'x') (3-tuple)", (10, ((("b", 1, "x"), D(1), D(3)),), D(0)), 1),
    ("cell ('d', 2, 'x') (3-tuple)", (10, ((("d", 2, "x"), D(1), D(3)),), D(0)), 1),
    ("cell ('d',) (1-tuple)", (10, ((("d",), D(1), D(3)),), D(0)), 1),
    ("cell is the int 5", (10, ((5, D(1), D(3)),), D(0)), 1),
    ("instance with 2 parts", (10, ((D(1), D(1), D(2)),)), 1),
    ("unknown cell kind 'x'", make(10, [(("x", 1), D(1), D(2))]), 1),
]
for label, inst, k in cases:
    print(f"-- {label}")
    print("   " + "; ".join(f"{name}: {outcome(fn, inst, k)}" for name, fn in ENTRY))

print()
print("== B. well-formed inputs must NOT be refused")
ok = 0
bad = []
rng = random.Random(4)
class MyInt(int):
    pass
wf = [
    ("zero columns", make(10, [], D(0)), 1),
    ("zero columns top blank", make(10, [], B(1)), 1),
    ("k above the largest level", make(10, [(B(1), D(1), D(2))]), 5),
    ("top written 2 (never valid, but a digit of the base)", make(10, [(B(1), B(1), B(1))], D(2)), 1),
    ("top written 1 in base 2", make(2, [(D(1), D(1), D(0))], D(1)), 1),
    ("huge base", make(2 ** 2000 + 1, [(D(2 ** 2000), B(1), B(2))], B(2)), 2),
    ("int subclass", make(MyInt(10), [(D(MyInt(9)), B(1), D(MyInt(0)))], D(1)), 1),
    ("columns given as lists of tuples", (10, [[D(1), B(1), D(2)]], D(0)), 1),
]
for label, inst, k in wf:
    for name, fn in ENTRY[:9]:
        o = outcome(fn, inst, k) if not (name == "brute_force" and inst[0] > 100) and not (name in ("solve", "decide", "exactly_one_statement", "has_unique_solution") and inst[0] > 100) else "skipped"
        if o.endswith("Error"):
            bad.append((label, name, o))
        ok += 1
# random well-formed instances, all entry points that take k
for _ in range(20000):
    n = rng.choice([2, 3, 4, 5, 10, 61, 10 ** 18])
    k = rng.randint(1, 4)
    m = rng.randint(0, 3)
    cell = lambda: D(rng.randrange(n)) if rng.random() < 0.5 else B(rng.randint(1, k))
    inst = make(n, [(cell(), cell(), cell()) for _ in range(m)], cell() if rng.random() < 0.5 else D(rng.randrange(2)))
    try:
        R.check_instance(inst, k)
        R.check_instance(inst)
        ok += 1
    except Exception as e:
        bad.append(("random", inst, k, repr(e)))
print(f"well-formed cases tried: {ok}; refused or crashed: {len(bad)}")
for b in bad[:10]:
    print("   ", b)
try:
    import numpy as np
    inst = make(np.int64(10), [(D(np.int64(1)), B(1), D(np.int64(2)))])
    print("numpy.int64 base and digits:", outcome(ENTRY[3][1], inst, 1))
except ImportError:
    print("numpy not installed; numpy integers not tried (isinstance(x, int) is False for them)")

print()
print("== C. silent wrong answer on a malformed instance that check_instance lets through")
inst = (10, ((("b", 1, "x"), D(1), D(3)),), D(0))
print("cell ('b', 1, 'x') + 1 = 3, base 10, k = 1: brute_force", outcome(ENTRY[0][1], inst, 1),
      "| solve", outcome(ENTRY[1][1], inst, 1), "| solve_fast", outcome(ENTRY[3][1], inst, 1))
