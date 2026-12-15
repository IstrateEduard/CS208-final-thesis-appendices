"""Round 4, check 4(c): do the 22 changes of bookworm/experiments/planted_errors.py really make
fast.py wrong, and are C3a and C3b really harmless?

Every change is applied to the text of bookworm/fast.py IN MEMORY (the edits are imported from
planted_errors.py; no file is written) and the changed solve_fast is compared
 (1) with the definition (restoration.brute_force) on every instance of: base 2, 3, 4 with one
     column (levels 1..3), base 2 with two columns (levels 1, 2), base 3 with two columns
     (level 1); fillings checked by the definition;
 (2) with the unchanged solve_fast on 12,000 random dense instances with bases 5 to 10^18,
     1 to 6 columns, levels 1 to 4; fillings checked by the unchanged exactly_one_fast.
A crash (exception) is counted separately from a wrong answer.
Run: python3 -B research/bookworm/verification/round4/diff_check4_mutants.py
"""
import os, sys, itertools, random, types, importlib.util, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R
from bookworm import fast as F
D, B, make = R.D, R.B, R.make

spec = importlib.util.spec_from_file_location("planted_errors", os.path.join(ROOT, "bookworm", "experiments", "planted_errors.py"))
PE = importlib.util.module_from_spec(spec)
spec.loader.exec_module(PE)
SRC = open(os.path.join(ROOT, "bookworm", "fast.py"), encoding="utf-8").read()

def mutant(name):
    text = SRC
    for old, new in PE.CHANGES[name][1]:
        assert text.count(old) == 1, (name, old)
        text = text.replace(old, new)
    mod = types.ModuleType("bookworm.fast_" + name)
    mod.__package__ = "bookworm"
    exec(compile(text, "fast_" + name + ".py", "exec"), mod.__dict__)
    return mod

def show(inst):
    base, cols, top = inst
    def c(x):
        return str(x[1]) if x[0] == "d" else ("_" if x[1] == 1 else chr(ord("A") + x[1] - 2))
    a = " ".join(c(col[0]) for col in reversed(cols))
    b = " ".join(c(col[1]) for col in reversed(cols))
    s = " ".join(c(col[2]) for col in reversed(cols))
    return f"base {base}: [{a}] + [{b}] = [{c(top)} | {s}]"

# ---- (1) exhaustive small families with the truth from the definition
t0 = time.time()
small = []
for base, m, levels in ((2, 1, (1, 2, 3)), (3, 1, (1, 2, 3)), (4, 1, (1, 2, 3)), (2, 2, (1, 2)), (3, 2, (1,))):
    for k in levels:
        cell_opts = [D(v) for v in range(base)] + [B(j) for j in range(1, k + 1)]
        top_opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        for cols in itertools.product(itertools.product(cell_opts, repeat=3), repeat=m):
            for top in top_opts:
                inst = make(base, cols, top)
                small.append((inst, k, R.brute_force(inst, k)))
# ---- (2) random instances, truth = unchanged program
rng = random.Random(2604)
big = []
while len(big) < 12000:
    base = rng.choice((5, 7, 10, 24, 61, 2739, 10 ** 18))
    k = rng.randint(1, 4)
    m = rng.randint(1, 6)
    planted = rng.random() < 0.7
    cols, carry = [], 0
    for _ in range(m):
        edge = rng.random() < 0.4
        pick = (lambda: rng.choice((0, 1, base - 2, base - 1))) if edge else (lambda: rng.randrange(base))
        a, b = pick(), pick()
        s = (a + b + carry) % base if planted else pick()
        carry = (a + b + carry) // base
        cols.append(tuple(D(v) if rng.random() < 0.4 else B(rng.randint(1, k)) for v in (a, b, s)))
    top = D(carry) if rng.random() < 0.7 else B(rng.randint(1, k))
    inst = make(base, cols, top)
    big.append((inst, k, F.solve_fast(inst, k)[0]))
print(f"instances: {len(small)} small (truth: the definition), {len(big)} random with bases 5 to 10^18 (truth: unchanged solve_fast); prepared in {time.time() - t0:.0f}s")
print()

def good_filling_small(inst, k, w):
    return w is not None and (R.is_valid(inst, w) if k == 1 else R.brute_exactly_one(inst, k - 1, w))

def good_filling_big(inst, k, w):
    if w is None:
        return False
    try:
        filled = R.fill(inst, w)
        if k == 1:
            return not R.blanks(filled) and F.exactly_one_fast(filled, 1)
        return F.exactly_one_fast(filled, k - 1)
    except Exception:
        return False

for name in PE.CHANGES:
    what, _, real = PE.CHANGES[name]
    mod = mutant(name)
    res = {}
    first = {}
    for label, data, good in (("small", small, good_filling_small), ("big", big, good_filling_big)):
        wrong = crash = badfill = 0
        for inst, k, truth in data:
            try:
                got, w = mod.solve_fast(inst, k)
            except Exception as e:
                crash += 1
                first.setdefault("crash", (label, inst, k, truth, type(e).__name__))
                continue
            if got != truth:
                wrong += 1
                first.setdefault("answer", (label, inst, k, truth, got))
            elif got and not good(inst, k, w):
                badfill += 1
                first.setdefault("filling", (label, inst, k, truth, w))
        res[label] = (wrong, badfill, crash)
    print(f"{name:4s} {what}")
    print(f"     small: wrong answers {res['small'][0]}, wrong fillings {res['small'][1]}, crashes {res['small'][2]} of {len(small)};"
          f"   random: wrong answers {res['big'][0]}, wrong fillings {res['big'][1]}, crashes {res['big'][2]} of {len(big)}")
    for kind in ("answer", "filling", "crash"):
        if kind in first:
            label, inst, k, truth, got = first[kind]
            print(f"     first wrong {kind} ({label}): level {k}, {show(inst)}: truth {truth}, changed program: {got}")
    total = sum(sum(v) for v in res.values())
    verdict = "WRONG on some instance" if res["small"][0] + res["small"][1] + res["big"][0] + res["big"][1] else ("only crashes" if total else "no difference found")
    print(f"     => {verdict}   (the script says: {'makes the program wrong' if real else 'changes no answer'})")
