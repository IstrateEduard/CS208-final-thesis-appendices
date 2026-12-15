"""Round-2 audit: spot checks against the DEFINITION on instance families that the project's
generators do not produce, plus the worked examples of Section 6 of the note.

The definition is evaluated by a function written here (`my_def`): validity by integer
arithmetic (addend + addend == sum as numbers), quantifiers by plain enumeration with exact
counts.  It shares no code with bookworm/ or with ref_impl.py.

usage: python3 -B research/bookworm/verification/round2/audit_spotchecks.py [family ...]
"""
import os, sys, itertools, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
ROOT = os.environ.get("AUDIT_BOOKWORM_ROOT", ROOT)      # lets the same checks be pointed at a mutated copy of bookworm/
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(HERE))
from bookworm.restoration import make, D, B, parse, brute_force, solve, printed_level2, thesis_level2, count_solutions, blanks
from bookworm.fast import solve_fast
import ref_impl


def my_def(inst, k, want_witness_ok=None):
    """EXISTS v_k EXISTS! v_{k-1} ... EXISTS! v_1 : A + B = S as integers.
    If want_witness_ok is a filling of the level-k blanks, returns instead whether
    EXISTS! v_{k-1} ... EXISTS! v_1 holds for it (for k = 1: whether it is valid)."""
    n, cols, top = inst
    m = len(cols)
    cells = {}                      # (row, position) -> written digit or None ; row 2 has m+1 positions
    level = {}
    for i, col in enumerate(cols):
        for r, c in enumerate(col):
            cells[(r, i)] = c[1] if c[0] == "d" else None
            if c[0] == "b":
                level[(r, i)] = c[1]
    cells[(2, m)] = top[1] if top[0] == "d" else None
    if top[0] == "b":
        level[(2, m)] = top[1]
    assert all(1 <= l <= k for l in level.values())
    by = {j: sorted(p for p, l in level.items() if l == j) for j in range(1, k + 1)}
    pw = [n ** i for i in range(m + 1)]
    val = dict(cells)

    def valid():
        A = sum(val[(0, i)] * pw[i] for i in range(m))
        Bn = sum(val[(1, i)] * pw[i] for i in range(m))
        S = sum(val[(2, i)] * pw[i] for i in range(m + 1))
        return A + Bn == S

    def exactly_one(j):
        if j == 0:
            return valid()
        cnt = 0
        for digits in itertools.product(range(n), repeat=len(by[j])):
            for p, d in zip(by[j], digits):
                val[p] = d
            if exactly_one(j - 1):
                cnt += 1            # exact count, no early exit: deliberately naive
        return cnt == 1

    if want_witness_ok is not None:
        for (ci, r), d in want_witness_ok.items():
            p = (r, ci) if ci < m else (2, m)
            assert level.get(p) == k, "witness assigns a cell that is not a level-k blank"
            val[p] = d
        assert all(val[p] is not None for p in by[k]), "witness does not fill every level-k blank"
        return exactly_one(k - 1) if k >= 2 else valid()
    for digits in itertools.product(range(n), repeat=len(by[k])):
        for p, d in zip(by[k], digits):
            val[p] = d
        if exactly_one(k - 1):
            return True
    return False


def to_ref(inst):
    n, cols, top = inst
    conv = lambda c: c[1] if c[0] == "d" else -c[1]
    return ref_impl.mk(n, [tuple(conv(c) for c in col) for col in cols], conv(top))


class Tally:
    def __init__(self, name):
        self.name = name; self.n = 0; self.yes = 0; self.bad = []; self.wit = 0; self.t0 = time.time(); self.ref = 0

    def check(self, inst, k, use_ref=False, use_solve=True):
        truth = my_def(inst, k)
        self.n += 1; self.yes += truth
        got_f, w_f = solve_fast(inst, k)
        if got_f != truth:
            self.bad.append(("solve_fast", k, inst))
        if use_solve:
            got_s, w_s = solve(inst, k)
            if got_s != truth:
                self.bad.append(("solve", k, inst))
            if got_s:
                if w_s is None or not my_def(inst, k, want_witness_ok=w_s):
                    self.bad.append(("solve witness", k, inst, w_s))
                self.wit += 1
        if got_f and k >= 2:
            if w_f is None or not my_def(inst, k, want_witness_ok=w_f):
                self.bad.append(("solve_fast witness", k, inst, w_f))
            self.wit += 1
        if use_ref:
            n, allcols = to_ref(inst)
            if ref_impl.bf_literal(n, allcols, k) != truth or ref_impl.tower_decide(n, allcols, k) != truth:
                self.bad.append(("ref_impl", k, inst))
            self.ref += 1

    def report(self):
        print(f"{self.name}: {self.n} instances ({self.yes} yes), {self.wit} returned fillings checked, "
              f"{self.ref} also compared with ref_impl; DISAGREEMENTS: {len(self.bad)}   ({time.time()-self.t0:.0f}s)", flush=True)
        for b in self.bad[:5]:
            print("   ", b, flush=True)
        return len(self.bad)


def fam_examples():
    """Worked examples of Section 6 of the note."""
    bad = 0
    rows = [
        # (base, a, b, s, expected definition answer at level 2, expected printed, expected thesis, expected number of solutions when all blanks are level 1)
        (10, "10_", "10_", "2_0", False, True, False),
        (10, "10A", "10_", "2__", False, True, True),
        (2, "01", "0_", "__", False, True, None),
        (10, "10_", "10_", "200", True, None, False),
    ]
    for base, a, b, s, d_exp, p_exp, t_exp in rows:
        inst = parse(base, a, b, s)
        d = my_def(inst, 2)
        res = dict(definition=d, brute_force=brute_force(inst, 2), solve=solve(inst, 2)[0], solve_fast=solve_fast(inst, 2)[0],
                   printed=printed_level2(inst), thesis=thesis_level2(inst))
        ok = (d == d_exp and res["brute_force"] == d and res["solve"] == d and res["solve_fast"] == d
              and (p_exp is None or res["printed"] == p_exp) and (t_exp is None or res["thesis"] == t_exp))
        bad += not ok
        print(f"  base {base}: {a} + {b} = {s}: {res}  {'as the note says' if ok else 'NOT AS THE NOTE SAYS'}")
    # "10_ + 10_ = 2_0 has 10 solutions"; "10A + 10_ = 2__: every choice of A leaves 10 solutions"; "01 + 0_ = __ has two solutions"
    c1 = count_solutions(parse(10, "10_", "10_", "2_0"))
    cA = [count_solutions(parse(10, f"10{A}", "10_", "2__")) for A in range(10)]
    c3 = count_solutions(parse(2, "01", "0_", "__"))
    c4 = count_solutions(parse(10, "10_", "10_", "200"))
    print(f"  solution counts: 10_+10_=2_0: {c1}; 10A+10_=2__ for A=0..9: {cA}; base 2 01+0_=__: {c3}; 10_+10_=200: {c4}")
    bad += not (c1 == 10 and cA == [10] * 10 and c3 == 2 and c4 == 1)
    print(f"Section 6 examples: DISAGREEMENTS with the note: {bad}", flush=True)
    return bad


def fam_sum_row_blank():
    """Every cell of the sum row (and the top cell) is a blank; the addends are written."""
    T = Tally("A. all blanks in the sum row (addends written; every level pattern; every addend digit)")
    for n, m, k in ((2, 1, 4), (2, 2, 4), (2, 3, 3), (3, 1, 4), (3, 2, 3), (4, 1, 4), (5, 2, 2)):
        for lv in itertools.product(range(1, k + 1), repeat=m + 1):
            for digs in itertools.product(range(n), repeat=2 * m):
                cols = [(D(digs[2 * i]), D(digs[2 * i + 1]), B(lv[i])) for i in range(m)]
                T.check(make(n, cols, B(lv[m])), k, use_ref=(T.n % 7 == 0))
    return T.report()


def fam_all_blank():
    """Every cell is a blank (addends, sum and top cell); every assignment of levels."""
    T = Tally("B. every cell blank (every level pattern)")
    for n, m, k in ((2, 1, 5), (2, 2, 3), (2, 2, 4), (3, 1, 4), (4, 1, 3), (5, 1, 3), (7, 1, 2)):
        for lv in itertools.product(range(1, k + 1), repeat=3 * m + 1):
            cols = [(B(lv[3 * i]), B(lv[3 * i + 1]), B(lv[3 * i + 2])) for i in range(m)]
            T.check(make(n, cols, B(lv[3 * m])), k, use_ref=(T.n % 50 == 0))
    return T.report()


def fam_single_level4():
    """Exactly one blank of level 4 among written digits, asked at level 4 (levels 1-3 empty);
    and one level-4 blank together with one level-1 blank."""
    T = Tally("C. a single level-4 blank among written digits (and with one extra level-1 blank)")
    for n, m in ((2, 1), (2, 2), (3, 1), (3, 2), (5, 1), (10, 1)):
        ncell = 3 * m + 1
        for pos in range(ncell):
            dig_opts = [range(n)] * (3 * m) + [range(min(n, 3))]          # top cell: written 0, 1, 2
            for digs in itertools.product(*dig_opts):
                cells = [D(d) for d in digs]
                cells[pos] = B(4)
                T.check(make(n, [tuple(cells[3 * i:3 * i + 3]) for i in range(m)], cells[3 * m]), 4, use_ref=(T.n % 11 == 0))
    rng = random.Random(20261124)
    for _ in range(4000):
        n = rng.choice([2, 3, 4, 7, 10, 13]); m = rng.randint(1, 3)
        cells = [D(rng.randrange(n)) for _ in range(3 * m)] + [D(rng.randrange(2))]
        p4, p1 = rng.sample(range(3 * m + 1), 2)
        cells[p4] = B(4); cells[p1] = B(rng.choice([1, 2, 3]))
        T.check(make(n, [tuple(cells[3 * i:3 * i + 3]) for i in range(m)], cells[3 * m]), 4)
    return T.report()


def fam_long_base2():
    """Many columns in base 2 (8 to 14 columns; the project's brute-force comparisons stop at 4)."""
    T = Tally("D. base 2 with 8 to 14 columns (random cells and erased additions, at most 13 blanks)")
    rng = random.Random(77001)
    while T.n < 6000:
        m = rng.randint(8, 14); k = rng.randint(1, 4)
        planted = rng.random() < 0.5
        p_blank = rng.choice([0.1, 0.2, 0.3])
        if planted:
            a = [rng.randrange(2) for _ in range(m)]; b = [rng.randrange(2) for _ in range(m)]
            cols, carry = [], 0
            for i in range(m):
                tot = a[i] + b[i] + carry
                cols.append(tuple(B(rng.randint(1, k)) if rng.random() < p_blank else D(v) for v in (a[i], b[i], tot % 2)))
                carry = tot // 2
            top = B(rng.randint(1, k)) if rng.random() < p_blank else D(carry)
        else:
            cols = [tuple(B(rng.randint(1, k)) if rng.random() < p_blank else D(rng.randrange(2)) for _ in range(3)) for _ in range(m)]
            top = B(rng.randint(1, k)) if rng.random() < p_blank else D(rng.randrange(2))
        inst = make(2, cols, top)
        if len(blanks(inst)) > 13:
            continue
        T.check(inst, k, use_ref=(T.n % 25 == 0))
    return T.report()


def fam_large_base_definition():
    """solve_fast against the DEFINITION for bases above 10 (the project compares bases 11-60
    only with its own Section-4 algorithm).  Few blanks, so that enumeration is feasible;
    written digits biased to 0, 1, n-2, n-1."""
    T = Tally("E. bases 11 to 300 against the definition (at most 3 blanks, n^blanks <= 70000)")
    rng = random.Random(4242)
    while T.n < 5000:
        nb = rng.choice([1, 2, 2, 3, 3])
        n = rng.randint(11, 300 if nb <= 1 else 260 if nb == 2 else 41)
        if n ** nb > 70000:
            continue
        m = rng.randint(1, 3); k = rng.randint(1, 4)
        def dig():
            return rng.choice([0, 1, n - 2, n - 1]) if rng.random() < 0.6 else rng.randrange(n)
        planted = rng.random() < 0.6
        if planted:
            a = [dig() for _ in range(m)]; b = [dig() for _ in range(m)]
            cells, carry = [], 0
            for i in range(m):
                tot = a[i] + b[i] + carry
                cells += [D(a[i]), D(b[i]), D(tot % n)]; carry = tot // n
            cells.append(D(carry))
        else:
            cells = [D(dig()) for _ in range(3 * m)] + [D(rng.randrange(2))]
        # blanks: often all in one column
        if rng.random() < 0.5 and nb <= 3:
            c = rng.randrange(m); pos = rng.sample([3 * c, 3 * c + 1, 3 * c + 2], nb)
        else:
            pos = rng.sample(range(3 * m + 1), nb)
        for p in pos:
            cells[p] = B(rng.randint(1, k))
        inst = make(n, [tuple(cells[3 * i:3 * i + 3]) for i in range(m)], cells[3 * m])
        T.check(inst, k, use_solve=(n <= 60))
    return T.report()


def fam_sum_and_one_addend_blank():
    """The sum row, the top cell and one whole addend row are blanks; the other addend is written."""
    T = Tally("F. sum row, top cell and one addend row all blank (every level pattern; every digit of the written addend)")
    for n, m, k in ((2, 1, 4), (2, 2, 3), (2, 3, 2), (3, 1, 4), (3, 2, 2), (4, 1, 3), (6, 1, 3)):
        for row in (0, 1):
            for lv in itertools.product(range(1, k + 1), repeat=2 * m + 1):
                for digs in itertools.product(range(n), repeat=m):
                    cols = []
                    for i in range(m):
                        c = [None, None, B(lv[2 * i + 1])]
                        c[row] = B(lv[2 * i]); c[1 - row] = D(digs[i])
                        cols.append(tuple(c))
                    T.check(make(n, cols, B(lv[2 * m])), k, use_ref=(T.n % 9 == 0))
    return T.report()


def fam_levels_5_6():
    """Levels 5 and 6 for the digit-free algorithm (the project's scripts stop at level 4; the
    round-1 referee ran levels 5 and 6 only for the Section 4 algorithm)."""
    T = Tally("G. levels 5 and 6: base 2 one column exhaustively; random instances in bases 2-4 with 1-3 columns")
    for k in (5, 6):
        opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        for cells in itertools.product(opts, repeat=4):
            T.check(make(2, [cells[:3]], cells[3]), k)
    rng = random.Random(5656)
    while T.n < 6400 + 6000:
        n = rng.choice([2, 2, 3, 4]); m = rng.randint(1, 3); k = rng.choice([5, 6])
        cells = [B(rng.randint(1, k)) if rng.random() < 0.6 else D(rng.randrange(n)) for _ in range(3 * m)]
        cells.append(B(rng.randint(1, k)) if rng.random() < 0.4 else D(rng.randrange(2)))
        inst = make(n, [tuple(cells[3 * i:3 * i + 3]) for i in range(m)], cells[3 * m])
        if n ** len(blanks(inst)) > 3000:
            continue
        T.check(inst, k, use_ref=(T.n % 40 == 0))
    return T.report()


FAMS = dict(examples=fam_examples, A=fam_sum_row_blank, B=fam_all_blank, C=fam_single_level4, D=fam_long_base2, E=fam_large_base_definition, F=fam_sum_and_one_addend_blank, G=fam_levels_5_6)
if __name__ == "__main__":
    which = sys.argv[1:] or list(FAMS)
    total = 0
    for w in which:
        total += FAMS[w]()
    print("TOTAL DISAGREEMENTS:", total)
