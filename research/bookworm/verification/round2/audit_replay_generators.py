"""Replays the random generators of bookworm/experiments/crosscheck.py and fast_crosscheck.py
(same seeds, same order of rng calls) WITHOUT brute force, to tabulate what the experiments
actually sampled: bases, numbers of columns, top cells, number of pieces (solve_fast stats),
size of R_i as seen by solve_fast.  The yes-counts (by solve_fast) are printed so the replay can
be compared with the evidence files.
usage: python3 -B research/bookworm/verification/round2/audit_replay_generators.py
"""
import os, sys, random, collections
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B, blanks
from bookworm.fast import solve_fast

def gen_crosscheck(rng, k, PLANTED):
    base = rng.randint(2, 10)
    m = rng.randint(1, 4)
    p_digit = rng.choice([0.3, 0.5, 0.7])
    if PLANTED:
        a = [rng.randrange(base) for _ in range(m)]
        b = [rng.randrange(base) for _ in range(m)]
        cols, carry = [], 0
        for i in range(m):
            total = a[i] + b[i] + carry
            digits = (a[i], b[i], total % base)
            carry = total // base
            cols.append(tuple(D(v) if rng.random() < p_digit else B(rng.randint(1, k)) for v in digits))
        top = D(carry) if rng.random() < 0.7 else B(rng.randint(1, k))
        return make(base, cols, top)
    def cell(limit):
        if rng.random() < p_digit:
            return D(rng.randrange(limit))
        return B(rng.randint(1, k))
    cols = [(cell(base), cell(base), cell(base)) for _ in range(m)]
    r = rng.random()
    top = D(0) if r < 0.4 else D(1) if r < 0.6 else cell(base)
    return make(base, cols, top)

def gen_fast(rng, k, bases, max_m, planted):
    base = rng.choice(bases)
    m = rng.randint(1, max_m)
    p_digit = rng.choice([0.3, 0.5, 0.7])
    if planted:
        a = [rng.randrange(base) for _ in range(m)]
        b = [rng.randrange(base) for _ in range(m)]
        cols, carry = [], 0
        for i in range(m):
            total = a[i] + b[i] + carry
            digits = (a[i], b[i], total % base)
            carry = total // base
            cols.append(tuple(D(v) if rng.random() < p_digit else B(rng.randint(1, k)) for v in digits))
        top = D(carry) if rng.random() < 0.7 else B(rng.randint(1, k))
        return make(base, cols, top)
    def cell(limit):
        return D(rng.randrange(limit)) if rng.random() < p_digit else B(rng.randint(1, k))
    cols = [(cell(base), cell(base), cell(base)) for _ in range(m)]
    r = rng.random()
    top = D(0) if r < 0.4 else D(1) if r < 0.6 else cell(base)
    return make(base, cols, top)

def summarise(name, insts_by_k):
    print("=====", name)
    bases = collections.Counter(); ms = collections.Counter(); tops = collections.Counter()
    nblanks = collections.Counter(); allpieces = 0; allwide = 0; maxlevel_used = collections.Counter()
    for k, insts in insts_by_k.items():
        yes = 0; mp = 0; wide = 0; inmodel = 0; top_ge2 = 0; nob = 0; full_levels = 0
        for inst in insts:
            st = {}
            got, _ = solve_fast(inst, k, st)
            yes += got; mp = max(mp, st["max_pieces"]); wide = max(wide, st["widest_reachable_set"])
            bases[inst[0]] += 1; ms[len(inst[1])] += 1
            t = inst[2]
            if t[0] == "d" and t[1] in (0, 1): inmodel += 1; tops["written 0/1"] += 1
            elif t[0] == "d": top_ge2 += 1; tops["written >=2"] += 1
            else: tops["blank"] += 1
            bl = blanks(inst)
            nblanks[min(len(bl), 8)] += 1
            if not bl: nob += 1
            lv = {c[1] for col in inst[1] for c in col if c[0] == "b"} | ({t[1]} if t[0] == "b" else set())
            if k in lv: full_levels += 1
        allpieces = max(allpieces, mp); allwide = max(allwide, wide)
        print(f"level {k}: {len(insts)} instances, yes (solve_fast) {yes}; top written 0/1: {inmodel}; top written >=2: {top_ge2}; "
              f"no blank at all: {nob}; has a level-{k} blank: {full_levels}; most pieces {mp}; largest R_i (solve_fast) {wide}")
    print("bases:", dict(sorted(bases.items())) if len(bases) < 15 else f"{len(bases)} distinct, min {min(bases)}, max {max(bases)}, least frequent {min(bases.values())}")
    print("columns:", dict(sorted(ms.items())))
    print("tops:", dict(tops))
    print("number of blanks (8 = 8 or more):", dict(sorted(nblanks.items())))
    print("overall most pieces:", allpieces, " overall largest R_i:", allwide)

for seed, planted, name in ((1, False, "crosscheck.py 20000 1"), (7, True, "crosscheck.py 20000 7 planted")):
    rng = random.Random(seed); N = 20000; out = {}
    for k in (1, 2, 3, 4):
        target = N if k < 4 else N // 4
        L = []
        while len(L) < target:
            inst = gen_crosscheck(rng, k, planted)
            if inst[0] ** len(blanks(inst)) > 60000:
                continue
            L.append(inst)
        out[k] = L
    summarise(name, out)

rng = random.Random(3); N = 10000
out = {}
for k in (1, 2, 3, 4):
    target = N if k < 4 else N // 4
    L = []
    while len(L) < target:
        inst = gen_fast(rng, k, [2, 2, 3, 3, 4, 5, 10], 4, planted=(len(L) % 2 == 0))
        if inst[0] ** len(blanks(inst)) > 60000:
            continue
        L.append(inst)
    out[k] = L
summarise("fast_crosscheck.py 10000 3, Part 2", out)
out = {}
for k in (1, 2, 3, 4):
    target = min(N // 2, 1500) if k < 4 else min(N // 8, 400)
    L = []
    while len(L) < target:
        L.append(gen_fast(rng, k, list(range(11, 61)), 6, planted=(len(L) % 2 == 0)))
    out[k] = L
summarise("fast_crosscheck.py 10000 3, Part 3", out)
