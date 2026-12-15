"""Round 3, lens "text" (second attempt): the new paragraph "Size of the numbers" of
Section 5.4 (note v0.3), tested by program.

Claims tested:
 (C1) every beta_j is constant on x <= -2n and on x >= 2n;
 (C2) with neighbouring equal pieces merged, all end points of pieces lie in [-2n, 2n];
 (C3) the numbers lo_p - dmax, lo_p - dmax + 1, hi_p - dmin, hi_p - dmin + 1 formed in the
      proof of Lemma 6 lie in [-4n, 4n].
Part A: from the DEFINITION of beta_j (Section 5.2) by enumeration of digits, bases 2..8,
        every pattern of cells with levels 0..5, j = 0..5.  No import from bookworm/.
Part B: with my own implementation of Lemma 5 and of the construction in the proof of
        Lemma 6 (written here from the text), merged and NOT merged, small and huge bases,
        levels up to 6; compared with the definition for bases 2..8 and with
        bookworm.fast.lift for all bases.
usage: python3 -B text_size_of_numbers.py
"""
import itertools, os, sys
from functools import lru_cache

SIGN = (1, 1, -1)


# ------------------------------------------------------------------ Part A: the definition
def definition_table(n, pattern, top, W):
    @lru_cache(maxsize=None)
    def beta(j, x):
        if j == 0:
            return {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}.get(x)
        rows = [r for r in range(3) if pattern[r] == j]
        counts = {}
        for ws in itertools.product(range(n), repeat=len(rows)):
            sub = beta(j - 1, x + sum(SIGN[r] * w for r, w in zip(rows, ws)))
            if j == 1 and sub is None:
                continue
            counts[sub] = min(2, counts.get(sub, 0) + 1)
        return frozenset(counts.items())
    return {j: [beta(j, x) for x in range(-W, W + 1)] for j in range(top + 1)}


print("Part A: definition by enumeration")
tables = {}
for n in range(2, 9):
    W = 4 * n + 6
    bad = 0
    tight_lo = tight_hi = False
    cases = 0
    for pattern in itertools.product(range(6), repeat=3):
        tab = definition_table(n, pattern, 5, W)
        tables[n, pattern] = tab
        for j, vals in tab.items():
            at = lambda x: vals[x + W]
            cases += 1
            if any(at(x) != at(-2 * n) for x in range(-W, -2 * n)):
                bad += 1; print("  C1 FAILS below", n, pattern, j)
            if any(at(x) != at(2 * n) for x in range(2 * n, W + 1)):
                bad += 1; print("  C1 FAILS above", n, pattern, j)
            tight_lo |= at(-2 * n + 1) != at(-2 * n)
            tight_hi |= at(2 * n - 1) != at(2 * n)
    print(f"  base {n}: {cases} (pattern, level) cases, window [-{W}, {W}]; violations of C1: {bad}; "
          f"-2n cannot be replaced by -2n+1: {tight_lo}; 2n cannot be replaced by 2n-1: {tight_hi}", flush=True)


# ------------------------------------------------------------------ Part B: Lemma 5 and Lemma 6 from the text
def cap_hits(lo, hi, dmin, dmax, r, x):
    if lo is not None and x < lo - dmax: return 0
    if hi is not None and x > hi - dmin: return 0
    if (lo is not None and x == lo - dmax) or (hi is not None and x == hi - dmin): return 1
    if r >= 2 or (r == 1 and (lo is None or hi is None or lo < hi)): return 2
    return 1


def chi_pieces(n):
    sp = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}
    out, lo = [], None
    for x in sorted(sp):
        if lo is None or lo <= x - 1:
            out.append((lo, x - 1, None))
        out.append((x, x, sp[x]))
        lo = x + 1
    out.append((lo, None, None))
    return out


def lift_text(prev, dmin, dmax, r, level, merge, formed):
    """the construction in the proof of Lemma 6; `formed` collects the numbers lo_p - dmax, ..."""
    live = [p for p in prev if not (level == 1 and p[2] is None)]
    cuts = set()
    for lo, hi, _ in live:
        if lo is not None: cuts |= {lo - dmax, lo - dmax + 1}
        if hi is not None: cuts |= {hi - dmin, hi - dmin + 1}
    formed.extend(cuts)
    cuts = sorted(cuts)
    if cuts:
        ivs = [(None, cuts[0] - 1)] + [(cuts[i], cuts[i + 1] - 1) for i in range(len(cuts) - 1)] + [(cuts[-1], None)]
    else:
        ivs = [(None, None)]
    out = []
    for lo, hi in ivs:
        x = lo if lo is not None else (hi if hi is not None else 0)
        counts = {}
        for plo, phi, val in live:
            c = cap_hits(plo, phi, dmin, dmax, r, x)
            if c:
                counts[val] = min(2, counts.get(val, 0) + c)
        v = frozenset(counts.items())
        if merge and out and out[-1][2] == v:
            out[-1] = (out[-1][0], hi, v)
        else:
            out.append((lo, hi, v))
    return out


def value(pieces, x):
    for lo, hi, v in pieces:
        if (lo is None or lo <= x) and (hi is None or x <= hi):
            return v
    raise AssertionError


ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm import fast as F

print("Part B: construction of Lemma 6 from the text (merged / not merged)")
import random
rng = random.Random(11)
BASES = list(range(2, 41)) + [61, 100, 257, 1000, 10 ** 6, 10 ** 9 + 7, 10 ** 18, 2 ** 64 + 13, 10 ** 30,
                              2 ** 521 - 1, 2 ** 1024 + 1, 2 ** 1100 + 1, 10 ** 400]
TOP = 6
worst = {}
for n in BASES:
    name = str(n) if n < 10 ** 7 else f"~2^{n.bit_length() - 1}"
    end_m = end_u = form_m = form_u = 0          # largest |end point| and |formed number|, merged and unmerged
    pieces_m = pieces_u = 0
    bad = cmp_def = cmp_fast = 0
    for pattern in itertools.product(range(TOP + 1), repeat=3):
        pm, pu, pf = chi_pieces(n), chi_pieces(n), F.base_pieces(n)
        for j in range(1, TOP + 1):
            rows = [r for r in range(3) if pattern[r] == j]
            A = sum(1 for r in rows if SIGN[r] > 0); S = len(rows) - A
            dmin, dmax = -(n - 1) * S, (n - 1) * A
            fm, fu = [], []
            pm = lift_text(pm, dmin, dmax, len(rows), j, True, fm)
            pu = lift_text(pu, dmin, dmax, len(rows), j, False, fu)
            pf = F.lift(pf, dmin, dmax, len(rows), j)
            if pf != pm:
                bad += 1; print("  DIFFERENT from bookworm.fast.lift", n, pattern, j)
            cmp_fast += 1
            pieces_m = max(pieces_m, len(pm)); pieces_u = max(pieces_u, len(pu))
            for P, which in ((pm, "m"), (pu, "u")):
                e = max((abs(v) for lo, hi, _ in P for v in (lo, hi) if v is not None), default=0)
                if which == "m": end_m = max(end_m, e)
                else: end_u = max(end_u, e)
                # C1 on the pieces: first piece reaches at least -2n, last piece starts at most at 2n
                if which == "m" and not (P[0][1] is None or P[0][1] >= -2 * n) or which == "m" and not (P[-1][0] is None or P[-1][0] <= 2 * n):
                    bad += 1; print("  C1/C2 FAILS", n, pattern, j)
            form_m = max([form_m] + [abs(v) for v in fm]); form_u = max([form_u] + [abs(v) for v in fu])
            # merged and unmerged describe the same function (spot check at all end points +-1)
            pts = {v + d for lo, hi, _ in pu for v in (lo, hi) if v is not None for d in (-1, 0, 1)} | {-2 * n - 1, -2 * n, 2 * n, 2 * n + 1, -5 * n, 5 * n}
            for x in pts:
                if value(pm, x) != value(pu, x):
                    bad += 1; print("  merged != unmerged", n, pattern, j, x); break
            if n <= 8 and max(pattern) <= 5 and j <= 5:
                tab = tables[n, pattern][j]; W = 4 * n + 6
                cmp_def += 1
                if any(value(pm, x) != tab[x + W] for x in range(-W, W + 1)):
                    bad += 1; print("  DIFFERENT from the definition", n, pattern, j)
    ok2 = end_m <= 2 * n; ok3 = form_m <= 4 * n and form_u <= 4 * n
    print(f"  base {name}: problems {bad}; compared with fast.lift {cmp_fast}, with the definition {cmp_def}; most pieces merged {pieces_m}, "
          f"not merged {pieces_u}; largest |end point| merged {'2n' if end_m == 2*n else end_m} (C2 {'ok' if ok2 else 'FAILS'}), not merged "
          f"{'2n' if end_u == 2*n else ('2n+%d' % (end_u-2*n) if end_u > 2*n else end_u)}; largest |formed number| merged "
          f"{'2n+%d' % (form_m-2*n) if form_m >= 2*n else form_m}, not merged {'2n+%d' % (form_u-2*n) if form_u >= 2*n else form_u} "
          f"(C3: {'ok' if ok3 else 'FAILS'})", flush=True)
