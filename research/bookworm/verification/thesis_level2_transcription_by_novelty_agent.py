"""The level-2 algorithm of Irino's 2025 master's thesis (proof of Theorem 4.2), read literally,
transcribed into the model of the FUN 2026 paper (no leading-zero rule), and compared with the
definition (brute force) and with the algorithm printed in FUN 2026 Section 6.2.
Scratch check only; uses the project's own module for the ground truth."""
import sys, itertools, random
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parents[3]))
from bookworm import restoration as R

def labels(inst):
    base = inst[0]
    cols = R.all_columns(inst)
    last = len(cols) - 1
    out = []
    for ci, col in enumerate(cols):
        r2 = [r for r, c in enumerate(col) if c == ("b", 2)]
        r1 = [r for r, c in enumerate(col) if c == ("b", 1)]
        black = bool(r2)
        lab = {}
        for cin in (0, 1):
            for cout in (0, 1):
                if ci == last and cout != 0:
                    lab[(cin, cout)] = 0
                    continue
                if not black:
                    ways = 0
                    for y in itertools.product(range(base), repeat=len(r1)):
                        d = dict(zip(r1, y))
                        a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                        t = a + b + cin
                        ways += (t % base == s and t // base == cout)
                    lab[(cin, cout)] = ways          # Lemma 3.7 / Theorem 3.4: number of assignments
                else:
                    ok = 0
                    for z in itertools.product(range(base), repeat=len(r2)):
                        ways = 0
                        for y in itertools.product(range(base), repeat=len(r1)):
                            d = dict(zip(r2, z)); d.update(zip(r1, y))
                            a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                            t = a + b + cin
                            ways += (t % base == s and t // base == cout)
                        if ways == 1:
                            ok = 1; break
                    lab[(cin, cout)] = ok            # Lemma 4.4: label 1 if the white blanks can be made unique
        if not black:                                 # pruning rule for white columns
            new = dict(lab)
            for cin in (0, 1):
                if lab[(cin, 0)] != 0 and lab[(cin, 1)] != 0:
                    new[(cin, 0)] = new[(cin, 1)] = 0
                for cout in (0, 1):
                    if lab[(cin, cout)] >= 2:
                        new[(cin, cout)] = 0
            lab = new
        out.append(lab)
    return out

def thesis_level2(inst):
    reach = {0}
    for lab in labels(inst):
        reach = {cout for cin in reach for cout in (0, 1) if lab[(cin, cout)] == 1}
    return 0 in reach

def show(name, inst):
    print(f"{name}: definition={R.brute_force(inst, 2)}  thesis_alg={thesis_level2(inst)}  FUN_printed={R.printed_level2(inst)}  tower={R.decide(inst, 2)}")

if __name__ == "__main__":
    show("A  100+100=200, units blank (level 1 only)   ", R.parse(10, "10_", "10_", "200"))
    show("A' 1A0_ + 100_ = 2500                         ", R.parse(10, "1A0_", "100_", "2500"))
    show("B  10A + 10_ = 2__                            ", R.parse(10, "10A", "10_", "2__"))
    show("note's example 10_ + 10_ = 2_0                ", R.parse(10, "10_", "10_", "2_0"))
    # random comparison on small instances (top cell a written digit, as in the paper's model)
    rng = random.Random(20261124)
    stats = {"n": 0, "thesis_fp": 0, "thesis_fn": 0, "fun_fp": 0, "fun_fn": 0, "yes": 0}
    for _ in range(20000):
        base = rng.choice([2, 3, 4, 5])
        m = rng.choice([1, 2, 3])
        def cell():
            r = rng.random()
            if r < 0.45: return R.D(rng.randrange(base))
            if r < 0.80: return R.B(1)
            return R.B(2)
        cols = [(cell(), cell(), cell()) for _ in range(m)]
        inst = R.make(base, cols, R.D(rng.choice([0, 1])))
        truth = R.brute_force(inst, 2)
        t = thesis_level2(inst); f = R.printed_level2(inst)
        stats["n"] += 1; stats["yes"] += truth
        stats["thesis_fp"] += (t and not truth); stats["thesis_fn"] += (truth and not t)
        stats["fun_fp"] += (f and not truth); stats["fun_fn"] += (truth and not f)
    print(stats)
