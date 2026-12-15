"""Round 3 / code lens, check 4a: the paragraph "Size of the numbers" of Section 5.4, checked on
the program.

bookworm/fast.py is NOT modified.  Its source is loaded into a fresh module object (a copy in
memory) and run on instances whose base and written digits are objects of class T, a subclass
of int that records the result of EVERY +, -, * and unary minus in which such a number takes
part.  Every number the program derives from the base or from a digit is therefore seen.

Claims checked:
 (a) every finite end point of every list of pieces returned by `lift` (neighbours merged)
     lies in [-2n, 2n];
 (b) every number formed while `lift` runs lies in [-4n, 4n];
 (c) (not claimed in 5.4, needed for the running-time paragraph of 5.5) every number formed
     anywhere in solve_fast / exactly_one_fast lies in [-4n, 4n].
Part 1: every pattern of cells (written, or blank of level 1..6) - 343 patterns - lifted through
        levels 1..6, for 13 bases.
Part 2: random instances through solve_fast (k = 1..6) and exactly_one_fast.
"""
import os, sys, types, random, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R

src = open(os.path.join(ROOT, "bookworm", "fast.py")).read()
assert "from .restoration import" in src
src = src.replace("from .restoration import", "from bookworm.restoration import")
F = types.ModuleType("fast_copy")
exec(compile(src, "fast_copy(bookworm/fast.py)", "exec"), F.__dict__)

REC = {"where": "other", "lift": [0, 0], "other": [0, 0], "ops": 0}


class T(int):
    __slots__ = ()

    def _r(v):
        v = T(v)
        slot = REC[REC["where"]]
        if v < slot[0]:
            slot[0] = int(v)
        if v > slot[1]:
            slot[1] = int(v)
        REC["ops"] += 1
        return v

    def __add__(self, o): return T._r(int(self) + int(o))
    def __radd__(self, o): return T._r(int(o) + int(self))
    def __sub__(self, o): return T._r(int(self) - int(o))
    def __rsub__(self, o): return T._r(int(o) - int(self))
    def __mul__(self, o): return T._r(int(self) * int(o))
    def __rmul__(self, o): return T._r(int(o) * int(self))
    def __neg__(self): return T._r(-int(self))


_orig_lift = F.lift
END = {"lo": None, "hi": None}          # extreme finite end points seen, as (value, n)


def lift_checked(prev, dlo, dhi, r, level):
    REC["where"] = "lift"
    try:
        out = _orig_lift(prev, dlo, dhi, r, level)
    finally:
        REC["where"] = "other"
    n = CUR["n"]
    for lo, hi, _ in out:
        for e in (lo, hi):
            if e is None:
                continue
            CUR["ends"] += 1
            if not (-2 * n <= e <= 2 * n):
                CUR["bad_ends"].append((n, int(e)))
            CUR["emin"] = e if CUR["emin"] is None else min(CUR["emin"], e)
            CUR["emax"] = e if CUR["emax"] is None else max(CUR["emax"], e)
    return out


F.lift = lift_checked
CUR = {}


def fresh(n):
    CUR.clear()
    CUR.update(n=n, ends=0, bad_ends=[], emin=None, emax=None)
    REC["lift"] = [0, 0]
    REC["other"] = [0, 0]
    REC["ops"] = 0


def rel(v, n):
    """v written as a*n + b with small b."""
    a, b = divmod(v, n)
    if b > n // 2 and n > 20:
        a, b = a + 1, b - n
    return f"{a}n{b:+d}" if n > 20 else str(v)


def name(n):
    return str(n) if n < 10 ** 7 else f"~2^{n.bit_length() - 1}"


BASES = [2, 3, 4, 5, 6, 7, 8, 9, 10, 10 ** 6, 10 ** 18, (1 << 1024) + 643, (1 << 2000) + 1]
LEV = 6
all_bad = 0

print("Part 1: all 343 patterns of cells, lifts for levels 1..6")
cells = ["d"] + list(range(1, LEV + 1))
for n in BASES:
    fresh(n)
    tn = T(n)
    pieces_max = 0
    for pat in itertools.product(cells, repeat=3):
        col = tuple(("d", T(0)) if c == "d" else ("b", c) for c in pat)
        f = F.Fast((tn, (col,), ("d", T(0))), LEV + 1)
        k0, pieces = f.profile(col)
        pieces_max = max(pieces_max, f.max_pieces)
    lo, hi = REC["lift"]
    ok = (-4 * n <= lo) and (hi <= 4 * n) and not CUR["bad_ends"]
    all_bad += (not ok)
    print(f"  base {name(n):>8}: {CUR['ends']:6d} end points, in [{rel(CUR['emin'], n)}, {rel(CUR['emax'], n)}], "
          f"outside [-2n, 2n]: {len(CUR['bad_ends'])}; numbers formed in lift in [{rel(lo, n)}, {rel(hi, n)}]; "
          f"max pieces {pieces_max}; {'ok' if ok else 'VIOLATION'}", flush=True)

print("Part 2: random instances through solve_fast (k = 1..6) and exactly_one_fast; all numbers formed anywhere")
rng = random.Random(2026)
for n in BASES:
    fresh(n)
    tn = T(n)
    runs = 0
    lo_o = hi_o = 0
    for it in range(600):
        k = 1 + it % 6
        m = rng.randint(1, 8)
        p_digit = rng.choice([0.2, 0.5, 0.8])

        def dig():
            if rng.random() < 0.7:
                return T(rng.choice([0, 1, 2, n - 3, n - 2, n - 1]) % n)
            return T(rng.randrange(n))

        def cell():
            return ("d", dig()) if rng.random() < p_digit else ("b", rng.randint(1, k))

        cols = tuple(tuple(cell() for _ in range(3)) for _ in range(m))
        top = cell() if rng.random() < 0.5 else ("d", T(rng.choice([0, 1])))
        inst = (tn, cols, top)
        F.solve_fast(inst, k)
        F.exactly_one_fast(inst, k)
        runs += 1
    lo, hi = REC["lift"]
    lo2, hi2 = REC["other"]
    ok = (-4 * n <= min(lo, lo2)) and (max(hi, hi2) <= 4 * n) and not CUR["bad_ends"]
    all_bad += (not ok)
    print(f"  base {name(n):>8}: {runs} instances, {REC['ops']} recorded operations; end points in "
          f"[{rel(CUR['emin'], n)}, {rel(CUR['emax'], n)}], outside [-2n, 2n]: {len(CUR['bad_ends'])}; "
          f"in lift [{rel(lo, n)}, {rel(hi, n)}]; elsewhere in the program [{rel(lo2, n)}, {rel(hi2, n)}]; "
          f"{'ok' if ok else 'VIOLATION'}", flush=True)
print("VIOLATIONS:", all_bad)
