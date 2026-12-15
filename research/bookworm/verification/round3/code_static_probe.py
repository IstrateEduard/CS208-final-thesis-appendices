"""Round 3 / code lens, check 1: probes that back the static reading of bookworm/fast.py and
bookworm/restoration.py::solve.  Everything is compared with direct enumeration of digits
written here (no logic of fast.py is used for checking).

A. _digits_for: every set of rows, every attainable d, bases 2..7; and unattainable d must raise.
B. capped_hits against enumeration, incl. infinite ends (None), bases 2..5.
C. Fast.profile (lift after lift) against the definition of beta_j by enumeration, j = 1..6,
   all 343 patterns of cells (written / blank of level 1..6), bases 2..5, x in [-2n-4, 2n+4];
   also value_at on every x, and the pieces must be a sorted partition with merged neighbours.
D. Edge instances for solve_fast and restoration.solve: no blank at all (valid and invalid),
   top digit >= 2, answer no, k larger than the largest level; witness {} versus None.
"""
import sys, itertools
import code_common as C
from bookworm import fast as F
from bookworm import restoration as R

SIGN = (1, 1, -1)
problems = []


def bad(*a):
    problems.append(a)
    if len(problems) <= 20:
        print("PROBLEM", a, flush=True)


# ---------------------------------------------------------------- A
nA = 0
for n in range(2, 8):
    for rows in itertools.chain.from_iterable(itertools.combinations(range(3), q) for q in range(4)):
        rows = list(rows)
        pos = sum(1 for r in rows if SIGN[r] > 0)
        neg = len(rows) - pos
        dlo, dhi = -(n - 1) * neg, (n - 1) * pos
        for d in range(dlo - 3, dhi + 4):
            nA += 1
            try:
                out = F._digits_for(rows, n, d)
                ok = True
            except AssertionError:
                ok = False
            if dlo <= d <= dhi:
                if not ok or set(out) != set(rows) or any(not (0 <= v < n) for v in out.values()) \
                        or sum(SIGN[r] * v for r, v in out.items()) != d:
                    bad("A digits_for", n, rows, d)
            elif ok:
                bad("A digits_for accepted an unattainable sum", n, rows, d, out)
print(f"A. _digits_for: {nA} cases")

# ---------------------------------------------------------------- B
nB = 0
for n in range(2, 6):
    for A_ in range(3):
        for S_ in range(2):
            r = A_ + S_
            dlo, dhi = -(n - 1) * S_, (n - 1) * A_
            ds = [sum(y) - sum(z) for y in itertools.product(range(n), repeat=A_)
                  for z in itertools.product(range(n), repeat=S_)]
            ends = [None] + list(range(-4, n + 5))
            for lo in ends:
                for hi in ends:
                    if lo is not None and hi is not None and lo > hi:
                        continue
                    for x in range(-3 * n - 6, 3 * n + 7):
                        nB += 1
                        true = sum(1 for d in ds if (lo is None or lo <= x + d) and (hi is None or x + d <= hi))
                        if F.capped_hits(lo, hi, dlo, dhi, r, x) != min(2, true):
                            bad("B capped_hits", n, A_, S_, lo, hi, x)
print(f"B. capped_hits: {nB} cases")

# ---------------------------------------------------------------- C
def chi(n, e):
    return {0: (0, 0), -1: (1, 0), n: (0, 1), n - 1: (1, 1)}.get(e)


def beta_enum(n, col, j, x, memo):
    key = (j, x)
    if key in memo:
        return memo[key]
    if j == 0:
        v = chi(n, x)
    else:
        rows = [r for r, c in enumerate(col) if c == ("b", j)]
        counts = {}
        for w in itertools.product(range(n), repeat=len(rows)):
            d = sum(SIGN[r] * y for r, y in zip(rows, w))
            b = beta_enum(n, col, j - 1, x + d, memo)
            if j == 1 and b is None:
                continue
            counts[b] = min(2, counts.get(b, 0) + 1)
        v = frozenset(counts.items())
    memo[key] = v
    return v


nC = 0
maxp = {}
LEV = 6
cells = [("d", 0)] + [("b", j) for j in range(1, LEV + 1)]
for n in range(2, 6):
    for col in itertools.product(cells, repeat=3):
        memo = {}
        for j in range(1, LEV + 1):
            inst = R.make(n, [col])
            f = F.Fast(inst, j + 1)
            k0, pieces = f.profile(tuple(col))
            if k0 != 0:
                bad("C k0", n, col)
            # partition, sorted, inclusive ends, neighbours differ
            if pieces[0][0] is not None or pieces[-1][1] is not None:
                bad("C ends", n, col, j)
            for a, b in zip(pieces, pieces[1:]):
                if a[1] is None or b[0] is None or b[0] != a[1] + 1 or a[2] == b[2]:
                    bad("C partition/merge", n, col, j, a, b)
            for p in pieces:
                if p[0] is not None and p[1] is not None and p[0] > p[1]:
                    bad("C empty piece", n, col, j, p)
            maxp[n] = max(maxp.get(n, 0), len(pieces))
            for x in range(-2 * n - 4, 2 * n + 5):
                nC += 1
                if F.value_at(pieces, x) != beta_enum(n, col, j, x, memo):
                    bad("C beta", n, col, j, x)
print(f"C. profile/lift/value_at against enumeration: {nC} (pattern, level, x) cases; largest number of pieces per base {maxp}")

# pieces for larger bases (no enumeration): maximum over the 64 patterns with levels 1..3
cells3 = [("d", 0)] + [("b", j) for j in range(1, 4)]
row = {}
for n in list(range(2, 13)) + [10 ** 6, 10 ** 18, 10 ** 30, 2 ** 2000 + 1]:
    best = 0
    for col in itertools.product(cells3, repeat=3):
        f = F.Fast(R.make(n, [col]), 4)
        best = max(best, len(f.profile(tuple(col))[1]))
    row[n if n < 10 ** 5 else f"~2^{n.bit_length()-1}"] = best
print("   largest number of pieces of beta_3 over all patterns:", row)

# ---------------------------------------------------------------- D
def show(tag, inst, k):
    cols = C.to_ints(inst)
    n = inst[0]
    a1, w1 = F.solve_fast(inst, k)
    a2, w2 = R.solve(inst, k)
    truth = C.my_brute(n, cols, k)
    okw = True
    for a, w in ((a1, w1), (a2, w2)):
        if a:
            okw = okw and C.check_filling(n, cols, k, w, C.oracle_brute)
        else:
            okw = okw and w is None
    if a1 != truth or a2 != truth or not okw:
        bad("D", tag, inst, k, a1, w1, a2, w2, truth)
    print(f"   {tag:52s} k={k}: truth {truth!s:5} fast {a1!s:5} {w1}  slow {a2!s:5} {w2}")


D_, B_ = R.D, R.B
print("D. edge instances")
for k in (1, 2, 3):
    show("no blank, valid 3+4=7 (base 10)", R.make(10, [(D_(3), D_(4), D_(7))]), k)
    show("no blank, invalid 3+4=8", R.make(10, [(D_(3), D_(4), D_(8))]), k)
    show("no blank, valid with carry 7+5=12", R.make(10, [(D_(7), D_(5), D_(2))], D_(1)), k)
    show("no blank, carry but top written 0", R.make(10, [(D_(7), D_(5), D_(2))], D_(0)), k)
    show("top written 2 (never valid)", R.make(10, [(B_(1), B_(1), B_(1))], D_(2)), k)
    show("zero columns, top 0", R.make(10, [], D_(0)), k)
    show("zero columns, top 1", R.make(10, [], D_(1)), k)
    show("zero columns, top blank level 1", R.make(10, [], B_(1)), k)
    show("one level-1 blank, no solution: _+9=3, top 0", R.make(10, [(B_(1), D_(9), D_(3))], D_(0)), k)
    show("base 2, all blank level 1, 3 columns", R.make(2, [(B_(1),) * 3] * 3, B_(1)), k)
show("level-2 blank only, k=3", R.make(5, [(B_(2), D_(1), B_(1))], D_(0)), 3)
show("level-2 and level-1, k=2, base 3", R.make(3, [(B_(2), B_(1), B_(1)), (B_(1), B_(2), D_(0))], B_(2)), 2)

# asserts as input validation: a blank above k
try:
    F.solve_fast(R.make(10, [(B_(2), D_(1), D_(1))]), 1)
    bad("D no assertion for a blank above k")
except AssertionError:
    print("   blank of level 2 with k = 1: AssertionError (as documented)")

print("PROBLEMS:", len(problems))
