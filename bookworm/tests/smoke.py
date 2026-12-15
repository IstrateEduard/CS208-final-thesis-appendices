"""Hand-checkable cases for the bookworm code (every claim below can be checked on paper)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from bookworm.restoration import (parse, brute_force, decide, has_unique_solution, count_solutions, printed_level2,
                                  thesis_level2, solve, is_valid, brute_exactly_one, filling_fits)
from bookworm.fast import decide_fast, solve_fast, has_unique_solution_fast


def all_three(inst, k, expect, label):
    b, d, f = brute_force(inst, k), decide(inst, k), decide_fast(inst, k)
    assert b == d == f == expect, (label, b, d, f, expect)
    for answer, filling in (solve(inst, k), solve_fast(inst, k)):
        if answer:
            assert filling_fits(inst, filling, k), (label, filling)
            assert is_valid(inst, filling) if k == 1 else brute_exactly_one(inst, k - 1, filling), (label, filling)
    print(f"ok  {label}: {expect}")

# 12 + 34 = 46: nothing to fill; completable, unique
p = parse(10, "12", "34", "46"); all_three(p, 1, True, "12+34=46 can be completed")
assert has_unique_solution(p) and has_unique_solution_fast(p)
# 1_ + 34 = 46: one way
p = parse(10, "1_", "34", "46")
assert count_solutions(p) == 1 and has_unique_solution(p) and has_unique_solution_fast(p); print("ok  1_+34=46 has one solution")
# _ + _ = 5 in base 10: six ways (0+5 .. 5+0)
p = parse(10, "_", "_", "5")
assert count_solutions(p) == 6 and not has_unique_solution(p) and not has_unique_solution_fast(p); print("ok  _+_=5 has six solutions")
# level 2: A + _ = 9 with A a level-2 blank: whatever A is, the level-1 blank is forced -> yes
all_three(parse(10, "A", "_", "9"), 2, True, "A+_=9 (level 2)")
# level 2: _ + _ = A (one column, no carry out): unique level-1 filling only for A = 0 -> yes
all_three(parse(10, "_", "_", "A"), 2, True, "_+_=A (level 2)")
# level 3: B + _ = A, sum has one digit. For each B, the A with a unique blank are A = B..9: exactly one only if B = 9 -> yes
all_three(parse(10, "B", "_", "A"), 3, True, "B+_=A (level 3)")
# level 3: 0 + _ = A: every A gives a unique blank, ten good A's, so not exactly one -> no
all_three(parse(10, "0", "_", "A"), 3, False, "0+_=A (level 3)")
# impossible sum, and a carry into an extra digit
all_three(parse(10, "5", "5", "9"), 1, False, "5+5=9 cannot be completed")
all_three(parse(10, "5", "5", "10"), 1, True, "5+5=10")

# ---- the examples of Section 6 of the note (level 2) ----
def published(base, a, b, s, truth, printed, thesis, solutions=None):
    p = parse(base, a, b, s)
    all_three(p, 2, truth, f"base {base}: {a} + {b} = {s}")
    assert printed_level2(p) == printed, ("printed", a, b, s)
    assert thesis_level2(p) == thesis, ("thesis", a, b, s)
    if solutions is not None:
        assert count_solutions(parse(base, a.replace("A", "_"), b.replace("A", "_"), s.replace("A", "_"))) == solutions
    print(f"      paper's printed algorithm: {printed}; thesis algorithm: {thesis}")

# ten solutions (0+0, or nine pairs with sum 10): not unique. Paper: yes (wrong). Thesis: no.
published(10, "10_", "10_", "2_0", truth=False, printed=True, thesis=False, solutions=10)
# for every A the level-1 blank is free: ten solutions each. Paper: yes (wrong). Thesis: yes (wrong).
published(10, "10A", "10_", "2__", truth=False, printed=True, thesis=True)
# two solutions, 11+10=101 and 11+11=110, on two carry sequences that are each "unique". Paper: yes (wrong).
published(2, "11", "1_", "1__", truth=False, printed=True, thesis=False, solutions=2)
published(2, "01", "0_", "__", truth=False, printed=True, thesis=False, solutions=2)
# only A = 5 leaves a unique solution (150 + 100 = 250). Thesis: no (wrong).
published(10, "1A_", "10_", "250", truth=True, printed=True, thesis=False)
# unique solution 100 + 100 = 200. Thesis, pruning rule read literally: no (wrong).
published(10, "10_", "10_", "200", truth=True, printed=True, thesis=False, solutions=1)

# ---- malformed input is refused by every solver (ValueError), not answered ----
from bookworm.restoration import make, D, B, exactly_one_statement
from bookworm.fast import exactly_one_fast
malformed = [
    ("a blank of level 2 when k = 1", make(10, [(B(2), D(1), D(1))]), 1),
    ("a written digit that is not a digit of the base", make(2, [(D(3), D(3), D(0))], D(1)), 1),
    ("base 1", make(1, [(D(0), D(0), D(0))]), 1),
    ("k = 0", make(10, [(D(1), D(1), D(2))]), 0),
    ("a cell that is not a pair", make(10, [(("b", 1, "x"), D(1), D(3))]), 1),
]
for label, inst, k in malformed:
    for fn in (brute_force, solve, solve_fast, exactly_one_statement, exactly_one_fast):
        try:
            fn(inst, k)
        except ValueError:
            continue
        raise AssertionError(("accepted malformed input", label, fn.__name__))
    print(f"ok  refused: {label}")
# a filling with a digit outside the base, or for the wrong cells, does not "fit"
p = parse(10, "_", "1", "11")
assert filling_fits(p, {(0, 0): 0}, 1) and not filling_fits(p, {(0, 0): 10}, 1) and not filling_fits(p, {}, 1)
assert not filling_fits(p, {(0, 0): 0, (0, 1): 1}, 1) and not filling_fits(p, None, 1)
print("ok  filling_fits refuses a digit outside the base and a filling of the wrong cells")
print("ALL PASS")
