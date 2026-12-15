"""Round 4, check 4(c), addition: concrete instances for A1, A2 (by the definition) and for D6,
D8 (against restoration.solve, the digit-trying algorithm of Section 4, and where small enough
against the definition).  Changes applied in memory only.
Run: python3 -B research/bookworm/verification/round4/diff_check4_d6_d8_a1_a2.py"""
import os, sys, random, types, importlib.util
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R
from bookworm import fast as F
D, B, make = R.D, R.B, R.make
spec = importlib.util.spec_from_file_location("planted_errors", os.path.join(ROOT, "bookworm", "experiments", "planted_errors.py"))
PE = importlib.util.module_from_spec(spec); spec.loader.exec_module(PE)
SRC = open(os.path.join(ROOT, "bookworm", "fast.py"), encoding="utf-8").read()
def mutant(name):
    text = SRC
    for old, new in PE.CHANGES[name][1]:
        assert text.count(old) == 1
        text = text.replace(old, new)
    mod = types.ModuleType("bookworm.fast_" + name); mod.__package__ = "bookworm"
    exec(compile(text, "fast_" + name + ".py", "exec"), mod.__dict__)
    return mod

print("A1: base 2, one column 0 + 1 = 0, top 0, no blank, asked at level 2")
inst = make(2, [(D(0), D(1), D(0))], D(0))
print("   definition:", R.brute_force(inst, 2), " unchanged solve_fast:", F.solve_fast(inst, 2), " with A1:", mutant("A1").solve_fast(inst, 2))
print("   (0 + 1 = 1, not 0: no valid filling, so the answer is no; A1 says yes)")
print("A2: base 3, one column 0 + 1 = _, top 0, asked at level 2")
inst = make(3, [(D(0), D(1), B(1))], D(0))
print("   definition:", R.brute_force(inst, 2), " unchanged solve_fast:", F.solve_fast(inst, 2), " with A2:", mutant("A2").solve_fast(inst, 2),
      " number of solutions:", R.count_solutions(inst))
print("   (the blank must be 1: exactly one solution, so the answer is yes; A2 says no)")

for name in ("D6", "D8"):
    mod = mutant(name)
    rng = random.Random(86)
    found = tried = 0
    while found < 3 and tried < 400000:
        tried += 1
        base = rng.choice((3, 4, 5, 6, 7))
        k = rng.randint(2, 4)
        m = rng.randint(2, 4)
        cols, carry = [], 0
        for _ in range(m):
            a, b = rng.randrange(base), rng.randrange(base)
            s = (a + b + carry) % base
            carry = (a + b + carry) // base
            cols.append(tuple(D(v) if rng.random() < 0.35 else B(rng.randint(1, k)) for v in (a, b, s)))
        inst = make(base, cols, D(carry) if rng.random() < 0.7 else B(rng.randint(1, k)))
        got = mod.solve_fast(inst, k)[0]
        if got != F.solve_fast(inst, k)[0]:
            slow = R.solve(inst, k)[0]
            nfill = base ** len(R.blanks(inst))
            brute = R.brute_force(inst, k) if nfill <= 2_000_000 else "not run"
            found += 1
            print(f"{name}: level {k}, {inst}")
            print(f"   with {name}: {got};  unchanged solve_fast: {F.solve_fast(inst, k)[0]};  restoration.solve (Section 4): {slow};  definition: {brute}  ({nfill} fillings)")
    print(f"{name}: {found} disagreeing instances found in {tried} random instances with bases 3 to 7")
