"""Round 2, lens "earlier work and the published algorithms": computations.

Independent of bookworm/restoration.py except where a comparison with it is the point.

  Part A  the note's five hand examples (Sections 6.1, 6.2) and extra examples, with the
          project's code, with my own brute force, and with my own transcriptions.
  Part B  my own transcription of the thesis algorithm (proof of Theorem 4.2), three readings:
            T1  literal
            T2  rule (a) only if both edges lead to a vertex from which the addition can
                still be completed (existence, all blanks treated alike)
            T3  rule (a) only if both edges lead to a vertex from which an all-1 path
                reaches the end in the already pruned part (columns are processed from the
                most significant one, as the thesis says)
          compared with thesis_level2 of the project (is that transcription faithful?), and
          with the definition, in the FUN model and in the THESIS'S OWN model (leading
          zeros forbidden, only instances that are legal there).
  Part C  the paper's Lemma 17, implemented from the case analysis of its proof with
          interval arithmetic, against enumeration.
  Part D  the printed FUN algorithm never answers "no" wrongly (necessity) on the same
          exhaustive families.

usage: python3 priorwork_checks.py
"""
import os, sys, itertools, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
sys.path.insert(0, ROOT)
from bookworm.restoration import (parse, make, D, B, brute_force, printed_level2, thesis_level2,
                                  count_solutions, decide)

T0 = time.time()


# --------------------------------------------------------------------------------------
# my own model code
# --------------------------------------------------------------------------------------
def columns(inst):
    base, cols, top = inst
    return [tuple(c) for c in cols] + [(("d", 0), ("d", 0), top)]


def allowed_digits(inst, ci, r, lz):
    """digits a blank in column ci, row r may take.  lz: the thesis's leading-zero rule
    (column m: rows 1, 2 never 0; row 3 not 0 when the sum has m digits)."""
    base, cols, top = inst
    m = len(cols)
    if lz and ci == m - 1:
        if r in (0, 1):
            return range(1, base)
        if r == 2 and top == ("d", 0):
            return range(1, base)
    return range(base)


def legal_in_thesis_model(inst):
    """written leading digits obey the same rule; the top cell is a written 0 or 1."""
    base, cols, top = inst
    if top not in (("d", 0), ("d", 1)):
        return False
    a, b, s = cols[-1]
    if a == ("d", 0) or b == ("d", 0):
        return False
    if s == ("d", 0) and top == ("d", 0):
        return False
    return True


def local_matrices(inst, ci, lz):
    """for column ci: dict  z (digits of its level-2 blanks) -> 2x2 matrix M[cin][cout] =
    number of fillings of its level-1 blanks consistent with (cin, cout)."""
    base = inst[0]
    col = columns(inst)[ci]
    last = ci == len(columns(inst)) - 1
    r2 = [r for r, c in enumerate(col) if c == ("b", 2)]
    r1 = [r for r, c in enumerate(col) if c == ("b", 1)]
    out = {}
    for z in itertools.product(*[allowed_digits(inst, ci, r, lz) for r in r2]):
        M = [[0, 0], [0, 0]]
        for y in itertools.product(*[allowed_digits(inst, ci, r, lz) for r in r1]):
            d = {}
            d.update(zip(r2, z))
            d.update(zip(r1, y))
            a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
            for cin in (0, 1):
                t = a + b + cin
                if t % base == s:
                    cout = t // base
                    if last and cout:
                        continue
                    M[cin][cout] += 1
        out[z] = M
    return out


def truth(inst, lz=False, informal=False):
    """Definition, level 2: some digits for the level-2 blanks leave exactly one solution.
    informal=True: a level-2 blank may also be turned into a level-1 blank (the thesis's
    informal description and its Figure 16).  Brute force over the level-2 blanks."""
    base = inst[0]
    ncol = len(columns(inst))
    if informal:
        cols = [list(c) for c in inst[1]]
        top = inst[2]
        pos = [(i, r) for i, c in enumerate(cols) for r, x in enumerate(c) if x == ("b", 2)]
        if top == ("b", 2):
            raise ValueError
        for keep in itertools.product((False, True), repeat=len(pos)):
            c2 = [list(c) for c in cols]
            for (i, r), k in zip(pos, keep):
                if not k:
                    c2[i][r] = ("b", 1)
            if truth(make(base, c2, top), lz=lz):
                return True
        return False
    mats = [local_matrices(inst, ci, lz) for ci in range(ncol)]
    for choice in itertools.product(*[list(m.values()) for m in mats]):
        v = [1, 0]
        for M in choice:
            v = [v[0] * M[0][0] + v[1] * M[1][0], v[0] * M[0][1] + v[1] * M[1][1]]
            if v == [0, 0]:
                break
        if v[0] == 1:
            return True
    return False


def my_thesis(inst, reading="T1", lz=False):
    """Proof of Theorem 4.2 of the thesis, my transcription."""
    ncol = len(columns(inst))
    lab, ex, black = [], [], []
    for ci in range(ncol):
        mats = local_matrices(inst, ci, lz)
        isb = any(c == ("b", 2) for c in columns(inst)[ci])
        black.append(isb)
        L, E = {}, {}
        for cin in (0, 1):
            for cout in (0, 1):
                counts = [M[cin][cout] for M in mats.values()]
                E[cin, cout] = any(c > 0 for c in counts)
                if isb:
                    L[cin, cout] = 1 if any(c == 1 for c in counts) else 0     # Lemma 4.4
                else:
                    L[cin, cout] = counts[0]                                   # as in Theorem 3.4
        lab.append(L)
        ex.append(E)
    # can the addition still be completed from carry c before column ci?  (existence)
    comp = [None] * (ncol + 1)
    comp[ncol] = {0: True, 1: False}
    for ci in range(ncol - 1, -1, -1):
        comp[ci] = {c: any(ex[ci][c, o] and comp[ci + 1][o] for o in (0, 1)) for c in (0, 1)}
    # pruning, from the most significant column down
    good = [None] * (ncol + 1)          # all-1 path to the end in the pruned graph
    good[ncol] = {0: True, 1: False}
    pruned = [None] * ncol
    for ci in range(ncol - 1, -1, -1):
        L = dict(lab[ci])
        if not black[ci]:
            for cin in (0, 1):
                if reading == "T1":
                    both = L[cin, 0] != 0 and L[cin, 1] != 0
                elif reading == "T2":
                    both = all(lab[ci][cin, o] != 0 and comp[ci + 1][o] for o in (0, 1))
                else:
                    both = all(lab[ci][cin, o] != 0 and good[ci + 1][o] for o in (0, 1))
                new = {0: lab[ci][cin, 0], 1: lab[ci][cin, 1]}
                if both:
                    new = {0: 0, 1: 0}
                for o in (0, 1):
                    if lab[ci][cin, o] >= 2:
                        new[o] = 0
                L[cin, 0], L[cin, 1] = new[0], new[1]
        pruned[ci] = L
        good[ci] = {c: any(L[c, o] == 1 and good[ci + 1][o] for o in (0, 1)) for c in (0, 1)}
    return good[0][0]


def my_printed(inst):
    """FUN Section 6.2 as printed: edge iff some level-2 digits leave exactly one level-1
    filling of the column for (cin, cout); path from carry 0 to carry 0."""
    ncol = len(columns(inst))
    reach = {0}
    for ci in range(ncol):
        mats = local_matrices(inst, ci, False)
        reach = {o for c in reach for o in (0, 1) if any(M[c][o] == 1 for M in mats.values())}
    return 0 in reach


def show(inst):
    base, cols, top = inst
    def ch(c):
        return str(c[1]) if c[0] == "d" else ("_" if c[1] == 1 else "A")
    rows = ["".join(ch(cols[i][r]) for i in range(len(cols) - 1, -1, -1)) for r in range(3)]
    t = "" if top == ("d", 0) else ch(top)
    return "base %d: %s + %s = %s%s" % (base, rows[0], rows[1], t, rows[2])


# --------------------------------------------------------------------------------------
print("PART A  hand examples  (_ level-1 blank, A level-2 blank)")
examples = [
    ("note 6.1 ex.1", 10, "10_", "10_", "2_0"),
    ("note 6.1 ex.2 / 6.2 ex.1", 10, "10A", "10_", "2__"),
    ("note 6.1 ex.3", 2, "01", "0_", "__"),
    ("note 6.2 ex.2", 10, "10_", "10_", "200"),
    ("novelty_check ex.", 10, "1A0_", "100_", "2500"),
    ("mine: 6.1 ex.3 without leading zeros", 2, "11", "1_", "1__"),
    ("mine: wrong no, robust", 10, "1A_", "10_", "250"),
    ("mine: wrong no, robust, base 2", 2, "1A1", "10_", "101_"),
]
print("  %-38s %-26s sols  def  proj.printed proj.thesis | my: def def(thesis model) def(informal) printed T1 T2 T3 T1lz"
      % ("", ""))
for name, base, a, b, t in examples:
    inst = parse(base, a, b, t)
    legal = legal_in_thesis_model(inst)
    row = (count_solutions(inst), brute_force(inst, 2), printed_level2(inst), thesis_level2(inst),
           truth(inst), truth(inst, lz=True) if legal else "n/a", truth(inst, informal=True),
           my_printed(inst), my_thesis(inst, "T1"), my_thesis(inst, "T2"), my_thesis(inst, "T3"),
           my_thesis(inst, "T1", lz=True) if legal else "n/a")
    assert row[1] == row[4] == decide(inst, 2)
    print("  %-38s %-26s %s" % (name, "%s + %s = %s" % (a, b, t), "  ".join(str(x) for x in row)))
inst = parse(10, "10A", "10_", "2__")
print("  10A + 10_ = 2__ : number of solutions for A = 0..9:",
      [sum(1 for x in range(10) for s1 in range(10) for s2 in range(10)
           if (A + x) % 10 == s1 and (A + x) // 10 == s2) for A in range(10)])
inst = parse(10, "1A_", "10_", "250")
print("  1A_ + 10_ = 250 : number of solutions for A = 0..9:",
      [sum(1 for x in range(10) for y in range(10)
           if (x + y) % 10 == 0 and (A + (x + y) // 10) == 5) for A in range(10)])

# --------------------------------------------------------------------------------------
print("\nPART B  the thesis algorithm on exhaustive families (level 2, top a written 0 or 1)")
for base, m in ((2, 1), (3, 1), (2, 2), (3, 2), (2, 3)):
    cell_opts = [D(v) for v in range(base)] + [B(1), B(2)]
    stats = {}
    first = {}
    n_all = n_legal = n_legal_with_A = 0
    differ_from_project = 0
    printed_wrong_no = printed_wrong_yes = 0
    for cells in itertools.product(cell_opts, repeat=3 * m):
        cols = [cells[3 * i:3 * i + 3] for i in range(m)]
        has2 = B(2) in cells
        for top in (D(0), D(1)):
            inst = make(base, cols, top)
            n_all += 1
            tr = truth(inst)
            t1 = my_thesis(inst, "T1")
            if t1 != thesis_level2(inst):
                differ_from_project += 1
            pr = my_printed(inst)
            if pr != printed_level2(inst):
                differ_from_project += 1
            printed_wrong_yes += (pr and not tr)
            printed_wrong_no += (tr and not pr)
            for name, ans in (("T1", t1), ("T2", my_thesis(inst, "T2")), ("T3", my_thesis(inst, "T3"))):
                key = ("FUN model", name)
                st = stats.setdefault(key, [0, 0, 0, 0])
                if ans != tr:
                    st[0 if ans else 1] += 1
                    if has2:
                        st[2 if ans else 3] += 1
            if legal_in_thesis_model(inst):
                n_legal += 1
                n_legal_with_A += has2
                trz = truth(inst, lz=True)
                tri = truth(inst, lz=True, informal=True)
                for name in ("T1", "T2", "T3"):
                    ans = my_thesis(inst, name, lz=True)
                    st = stats.setdefault(("thesis model", name), [0, 0, 0, 0])
                    if ans != trz:
                        st[0 if ans else 1] += 1
                        if has2:
                            st[2 if ans else 3] += 1
                            first.setdefault((name, "wrong yes" if ans else "wrong no"), show(inst))
                    st = stats.setdefault(("thesis model, informal definition", name), [0, 0, 0, 0])
                    if ans != tri:
                        st[0 if ans else 1] += 1
                        if has2:
                            st[2 if ans else 3] += 1
    print("  base %d, %d column(s): %d instances in the FUN model; %d legal in the thesis model (%d of them with a level-2 blank)"
          % (base, m, n_all, n_legal, n_legal_with_A))
    print("      my T1 / my printed vs the project's thesis_level2 / printed_level2: %d differences" % differ_from_project)
    print("      FUN algorithm as printed: %d wrong yes, %d wrong no" % (printed_wrong_yes, printed_wrong_no))
    for key in sorted(stats):
        st = stats[key]
        print("      %-36s %s: %d wrong yes, %d wrong no   (with a level-2 blank: %d, %d)"
              % (key[0], key[1], st[0], st[1], st[2], st[3]))
    for key in sorted(first):
        print("        thesis model, first %s of %s with a level-2 blank: %s" % (key[1], key[0], first[key]))
    print("      [%.0fs]" % (time.time() - T0), flush=True)

# --------------------------------------------------------------------------------------
print("\nPART C  the paper's Lemma 17, from the cases of its proof, against enumeration")


def lemma17(n, col, beta, alpha):
    """col: three cells, ('d', v) / ('b', 1) / ('b', 2).  beta carry-in, alpha carry-out.
    Returns whether some digits for the type-2 cells make the type-1 cells uniquely
    determined and the column consistent.  Intervals only, following the proof."""
    x = [c[1] if c[0] == "d" else 0 for c in col]
    t1 = [r for r, c in enumerate(col) if c == ("b", 1)]
    t2 = [r for r, c in enumerate(col) if c == ("b", 2)]
    C = x[0] + x[1] - x[2] - alpha * n + beta
    # range of z1 + z2 - z3 over the type-2 cells
    zlo = -(n - 1) * (2 in t2)
    zhi = (n - 1) * sum(1 for r in t2 if r in (0, 1))
    lo, hi = C + zlo, C + zhi              # the left-hand side  C + z1 + z2 - z3  takes every value in [lo, hi]
    # the right-hand side  y3 - y1 - y2 : which targets have exactly one representation
    if len(t1) == 0:                       # cases (1) with no blank, and (2)
        targets = [(0, 0)]
    elif len(t1) == 1:                     # case (3), and case (1) with one type-1
        targets = [(0, n - 1)] if t1 == [2] else [(-(n - 1), 0)]
    elif len(t1) == 2:                     # case (4), and case (1) with two type-1
        if t1 == [0, 1]:
            targets = [(0, 0), (-2 * (n - 1), -2 * (n - 1))]
        else:
            targets = [(n - 1, n - 1), (-(n - 1), -(n - 1))]
    else:                                  # case (1) with three type-1: y3 - y1 - y2 unique at the two ends
        targets = [(n - 1, n - 1), (-2 * (n - 1), -2 * (n - 1))]
    return any(not (hi < a or lo > b) for a, b in targets)


tested = bad = 0
for n in range(2, 8):
    opts = [D(v) for v in range(n)] + [B(1), B(2)]
    for col in itertools.product(opts, repeat=3):
        inst = make(n, [col], D(0))
        mats = local_matrices(inst, 0, False)
        for beta in (0, 1):
            for alpha in (0, 1):
                want = any(M[beta][alpha] == 1 for M in mats.values())
                tested += 1
                if lemma17(n, col, beta, alpha) != want:
                    bad += 1
                    if bad <= 5:
                        print("   MISMATCH", n, col, beta, alpha, want)
print("  bases 2..7, every column pattern and carry pair: %d tests, %d mismatches" % (tested, bad))
print("\ntotal time %.0fs" % (time.time() - T0))
