"""(1) The paper's Lemma 17, implemented case by case exactly as printed, against the
    edge rule of Section 6.2 evaluated by enumeration ("some type-2 assignment leaves
    exactly one type-1 filling consistent with (beta, alpha)"), for every column pattern
    and every pair of carries, bases 2..7.  If they agree, the per-edge test of the paper
    is right and the error of the printed algorithm lies only in the path criterion.
(2) Counterexamples to the printed level-2 algorithm that DO contain a type-2 blank, and
    the smallest counterexamples.
(3) The printed Section 6.1 reachability test read as a uniqueness test (Lemma 13).

usage: python3 check_lemma17_and_examples.py
"""
from itertools import product
from ref_impl import (printed_edge2, printed_level2, printed_level1, bf_grouping, bf_literal,
                      count_solutions_dp, Tower, mk, show)


def lemma17(n, col, beta, alpha):
    """Proof of Lemma 17 as printed.  x = type-0 part, y = type-1 part, z = type-2 part.
    Equation (1):  C + z1 + z2 - z3 = y3 - y1 - y2,  C := x1 + x2 - x3 - alpha*n + beta."""
    typ = [0 if c >= 0 else -c for c in col]
    x = [c if c >= 0 else 0 for c in col]
    C = x[0] + x[1] - x[2] - alpha * n + beta
    n1 = typ.count(1)
    n2 = typ.count(2)
    sign = (1, 1, -1)

    def z_values():
        """all values of z1 + z2 - z3 over assignments of the type-2 entries"""
        rows = [r for r in range(3) if typ[r] == 2]
        return {sum(sign[r] * v for r, v in zip(rows, vals)) for vals in product(range(n), repeat=len(rows))}

    if n2 == 0:
        # case (1): the type-1 variables must admit a unique assignment
        rows = [r for r in range(3) if typ[r] == 1]
        cnt = sum(1 for vals in product(range(n), repeat=len(rows))
                  if C == -sum(sign[r] * v for r, v in zip(rows, vals)))
        return cnt == 1
    if n1 == 0:
        # case (2): uniqueness is vacuous; some type-2 assignment must be consistent
        return any(C + zv == 0 for zv in z_values())
    if n1 == 1:
        # case (3): the left-hand side must fall into the range of y3 - y1 - y2
        if typ[2] == 1:
            lo, hi = 0, n - 1
        else:
            lo, hi = -(n - 1), 0
        return any(lo <= C + zv <= hi for zv in z_values())
    if n1 == 2:
        # case (4)
        if typ[2] != 1:
            special = (0, -2 * (n - 1))        # (i)  y3 = 0, y1 and y2 type-1
        else:
            special = (n - 1, -(n - 1))        # (ii) y3 and one of y1, y2 type-1
        return any(C + zv in special for zv in z_values())
    raise AssertionError("three type-1 entries and a type-2 entry cannot both occur")


def main():
    # ---------------- (1) ----------------
    total = bad = 0
    first = None
    for n in range(2, 8):
        opts = list(range(n)) + [-1, -2]
        for col in product(opts, repeat=3):
            for beta in (0, 1):
                for alpha in (0, 1):
                    total += 1
                    if lemma17(n, col, beta, alpha) != printed_edge2(n, col, beta, alpha):
                        bad += 1
                        first = first or (n, col, beta, alpha)
    print("(1) Lemma 17 case analysis vs the Section 6.2 edge rule by enumeration, bases 2-7: "
          "%d (column, carry-in, carry-out) triples, %d disagreements %s" % (total, bad, first or ""))

    # ---------------- (2) ----------------
    print("(2) counterexamples to the printed level-2 algorithm (true answer no, printed answer yes):")
    ex = [
        ("the note's example, 10_ + 10_ = 2_0", mk(10, [(-1, -1, 0), (0, 0, -1), (1, 1, 2)], 0)),
        ("same with the hundreds digit of the sum a TYPE-2 blank, 10_ + 10_ = [2]_0",
         mk(10, [(-1, -1, 0), (0, 0, -1), (1, 1, -2)], 0)),
        ("same with a type-2 blank in an addend, [1]0_ + 10_ = 2_0",
         mk(10, [(-1, -1, 0), (0, 0, -1), (-2, 1, 2)], 0)),
        ("base 2, two columns, 01 + 0_ = __", mk(2, [(1, -1, -1), (0, 0, -1)], 0)),
        ("base 10, two columns, 0_ + 0_ = _0", mk(10, [(-1, -1, 0), (0, 0, -1)], 0)),
    ]
    for label, (n, cols) in ex:
        truth = bf_literal(n, cols, 2)
        print("    %-70s solutions (all blanks free): %2d; definition: %s; Section-4 algorithm: %s; printed: %s"
              % (label, count_solutions_dp(n, cols), truth, Tower(n, cols, 2).decide(), printed_level2(n, cols)))
        assert truth is False and printed_level2(n, cols) is True and Tower(n, cols, 2).decide() is False

    # smallest counterexamples with at least one type-1 and one type-2 blank, base 2 and base 3, two columns
    for n in (2, 3):
        opts = list(range(n)) + [-1, -2]
        found = []
        for cells in product(opts, repeat=6):
            cols = [tuple(cells[0:3]), tuple(cells[3:6])]
            for alpha in (0, 1):
                allcols = cols + [(0, 0, alpha)]
                flat = [x for c in allcols for x in c]
                if -2 not in flat:
                    continue
                if printed_level2(n, allcols) and not bf_grouping(n, allcols, 2):
                    found.append(allcols)
        found.sort(key=lambda a: sum(1 for c in a for x in c if x < 0))
        print("    base %d, two columns, top a written 0/1, at least one type-2 blank: %d counterexamples; "
              "one with fewest blanks: %s" % (n, len(found), show(n, found[0])))

    # ---------------- (3) ----------------
    n, cols = mk(10, [(-1, -1, 0), (0, 0, -1), (1, 1, 2)], 0)
    print("(3) Section 6.1 reachability on the note's example: %s (it has %d solutions, so as a test for "
          "'has a UNIQUE solution' the printed argument of Lemma 13 answers wrongly)"
          % (printed_level1(n, cols), count_solutions_dp(n, cols)))


if __name__ == "__main__":
    main()
