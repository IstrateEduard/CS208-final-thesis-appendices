"""Round 4, check 4(b), addition.  restoration.is_valid does not check that the digits of a
filling are digits of the base, so "every returned filling checked against the definition"
(exhaustive_small.py) leaves the range of the digits and the set of filled cells unchecked.
Here: on all 184,820 instances of the families of exhaustive_small.py, every filling returned by
solve and solve_fast must assign exactly the level-k blanks and only integers in 0..n-1.
Run: python3 -B research/bookworm/verification/round4/diff_check4_filling_ranges.py"""
import os, sys, itertools
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B, solve, blanks, is_valid
from bookworm.fast import solve_fast

inst = make(10, [(B(1), D(1), D(1))], D(1))
print("is_valid accepts the non-digit 10 in base 10 ('10' + 1 = 11 in one column):", is_valid(inst, {(0, 0): 10}))

families = [(2, 1, (1, 2, 3, 4), None), (3, 1, (1, 2, 3), None), (2, 2, (1, 2, 3), None), (3, 2, (1, 2), None),
            (4, 1, (1, 2, 3), None), (5, 1, (1, 2, 3), None), (8, 1, (1, 2, 3), (0, 1, 7))]
tot = fills = bad = 0
for base, m, levels, digits in families:
    for k in levels:
        cell_opts = [D(v) for v in (digits if digits is not None else range(base))] + [B(j) for j in range(1, k + 1)]
        top_opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        for cols in itertools.product(itertools.product(cell_opts, repeat=3), repeat=m):
            for top in top_opts:
                inst = make(base, cols, top)
                tot += 1
                want = set(blanks(inst, k))
                for fn in (solve, solve_fast):
                    ans, w = fn(inst, k)
                    if ans:
                        fills += 1
                        if w is None or set(w) != want or not all(type(v) is int and 0 <= v < base for v in w.values()):
                            bad += 1
                            if bad <= 5:
                                print("BAD", fn.__name__, k, inst, w)
                    elif w is not None:
                        bad += 1
print(f"instances {tot}; fillings {fills}; fillings that do not assign exactly the level-k blanks, or with a value outside 0..n-1: {bad}")
