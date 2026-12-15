"""Round 4, check 2(b): the "possible remedy, not tried" of Section 8.

Claim: a level-1 state in which no counter equals 1 can never become accepting, so the four
such states could be made one (Q_1 with 6 states instead of 9), without changing any answer
at higher levels.

1. All 81 conceivable level-1 behaviours (functions {0,1}^2 -> {0,1,2}) and the ones that occur
   for columns in bases 2..4: T_1 maps D = {0,2}^2 into D; D is disjoint from Acc_1.
   Minimal number of classes of Q_1 (Myhill-Nerode, accepting = q_0 = 1) under these behaviours.
2. The solver with the four states merged (bookworm.fast.Fast.apply patched IN MEMORY: every
   level-1 result without a 1 is replaced by (0, 0); no file is changed), for k >= 2:
   answers against the definition on every instance of small families (bases 2..4) and on
   random instances (levels 2..5); returned fillings checked by the definition.
3. Does it help?  Largest set R_i with and without the merge on instances of the family of
   bookworm/experiments/state_growth.py (same generator, own seed).
Run: python3 -B research/bookworm/verification/round4/diff_check2_remedy.py
"""
import os, sys, itertools, random, time
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R
from bookworm import fast as F
D, B, make = R.D, R.B, R.make
PAIRS = [(0, 0), (1, 0), (0, 1), (1, 1)]
Q1 = list(itertools.product(range(3), repeat=2))
DEAD = [q for q in Q1 if 1 not in q]

def T1(beta, q):
    new = [0, 0]
    for (cin, cout), count in beta.items():
        new[cout] = min(2, new[cout] + count * q[cin])
    return tuple(new)

# ---------------------------------------------------------------- 1
all_betas = [dict(zip(PAIRS, vals)) for vals in itertools.product(range(3), repeat=4)]
closed = all(T1(b, q) in DEAD for b in all_betas for q in DEAD)
print(f"1. dead states (no counter equal to 1): {DEAD}")
print(f"   T_1(beta) maps dead states to dead states for all {len(all_betas)} conceivable behaviours: {closed}; "
      f"a dead state is accepting (q_0 = 1): {any(q[0] == 1 for q in DEAD)}")

def occurring(n):
    """level-1 behaviours beta_1(x) of all columns in base n (by enumeration of digits)."""
    special = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}
    out = set()
    for blanks in itertools.product((0, 1), repeat=3):
        rows = [r for r in range(3) if blanks[r]]
        for x in range(-3 * n - 3, 3 * n + 4):
            counts = {}
            for ws in itertools.product(range(n), repeat=len(rows)):
                p = special.get(x + sum((1, 1, -1)[r] * w for r, w in zip(rows, ws)))
                if p is not None:
                    counts[p] = min(2, counts.get(p, 0) + 1)
            out.add(frozenset(counts.items()))
    return out

def classes(betas):
    part = {q: (q[0] == 1) for q in Q1}
    while True:
        sig = {q: (part[q], tuple(part[T1(b, q)] for b in betas)) for q in Q1}
        ids = {}
        new = {q: ids.setdefault(sig[q], len(ids)) for q in Q1}
        if len(set(new.values())) == len(set(part.values())):
            return new
        part = new

c = classes(all_betas)
groups = {}
for q, i in c.items():
    groups.setdefault(i, []).append(q)
print(f"   classes of Q_1 under all 81 behaviours: {len(groups)}: {sorted(groups.values())}")
for n in (2, 3, 4):
    occ = [dict(b) for b in occurring(n)]
    occ = [{p: b.get(p, 0) for p in PAIRS} for b in occ]
    ok = all(T1(b, q) in DEAD for b in occ for q in DEAD)
    c = classes(occ)
    groups = {}
    for q, i in c.items():
        groups.setdefault(i, []).append(q)
    print(f"   base {n}: {len(occ)} level-1 behaviours occur; dead set closed: {ok}; classes of Q_1 under them: {len(groups)}: {sorted(groups.values())}")

# ---------------------------------------------------------------- 2
ORIG = F.Fast.apply
def merged_apply(self, j, obj, state):
    res = ORIG(self, j, obj, state)
    if j == 1 and 1 not in res:
        return (0, 0)
    return res

def solve_merged(inst, k, stats=None):
    assert k >= 2
    F.Fast.apply = merged_apply
    try:
        return F.solve_fast(inst, k, stats)
    finally:
        F.Fast.apply = ORIG

def check(inst, k, res):
    truth = R.brute_force(inst, k)
    got, w = solve_merged(inst, k)
    res["n"] += 1
    res["yes"] += truth
    if got != truth:
        res["bad"] += 1
        if res["bad"] <= 5:
            print("   WRONG ANSWER with merged states", k, inst)
    if got and not R.brute_exactly_one(inst, k - 1, w):
        res["bad_fill"] += 1

t0 = time.time()
print("2. merged solver against the definition")
for base, m, levels in ((2, 1, (2, 3, 4)), (3, 1, (2, 3)), (4, 1, (2, 3)), (2, 2, (2, 3)), (3, 2, (2,))):
    for k in levels:
        res = dict(n=0, yes=0, bad=0, bad_fill=0)
        cell_opts = [D(v) for v in range(base)] + [B(j) for j in range(1, k + 1)]
        top_opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        for cols in itertools.product(itertools.product(cell_opts, repeat=3), repeat=m):
            for top in top_opts:
                check(make(base, cols, top), k, res)
        print(f"   base {base}, {m} column(s), level {k}: all {res['n']} instances ({res['yes']} yes): wrong answers {res['bad']}, wrong fillings {res['bad_fill']}", flush=True)
rng = random.Random(404)
for k in (2, 3, 4, 5):
    res = dict(n=0, yes=0, bad=0, bad_fill=0)
    while res["n"] < 3000:
        base = rng.choice((2, 2, 3, 3, 4))
        m = rng.randint(2, 5)
        planted = rng.random() < 0.6
        cols, carry = [], 0
        for _ in range(m):
            a, b = rng.randrange(base), rng.randrange(base)
            s = (a + b + carry) % base if planted else rng.randrange(base)
            carry = (a + b + carry) // base
            cols.append(tuple(D(v) if rng.random() < 0.45 else B(rng.randint(1, k)) for v in (a, b, s)))
        top = D(carry) if rng.random() < 0.7 else B(rng.randint(1, k))
        inst = make(base, cols, top)
        if base ** len(R.blanks(inst)) > 30000:
            continue
        check(inst, k, res)
    print(f"   random, bases 2..4, 2 to 5 columns, level {k}: {res['n']} instances ({res['yes']} yes): wrong answers {res['bad']}, wrong fillings {res['bad_fill']}", flush=True)
print(f"   time {time.time() - t0:.0f}s")

# ---------------------------------------------------------------- 3
def growth_instance(rng, base, m, k):          # generator of bookworm/experiments/state_growth.py
    cols, carry = [], 0
    for _ in range(m):
        a, b = rng.randrange(base), rng.randrange(base)
        total = a + b + carry
        cells = [D(a), D(b), D(total % base)]
        carry = total // base
        forced = rng.randrange(3)
        for r in range(3):
            if r == forced:
                cells[r] = B(k)
            elif rng.random() < 0.5:
                cells[r] = B(rng.randint(1, k))
        cols.append(tuple(cells))
    return make(base, cols, D(carry))

print("3. largest set R_i without / with the merge (family of state_growth.py, seed 7, three instances per size)")
sys.setrecursionlimit(10000)
rng = random.Random(7)
for base_name, base in (("10", 10), ("10^18", 10 ** 18)):
    for k, sizes in ((2, (125, 1000)), (3, (125, 1000)), (4, (125, 250, 500, 1000)), (5, (60, 125))):
        for m in sizes:
            row = []
            for _ in range(3):
                inst = growth_instance(rng, base, m, k)
                s0, s1 = {}, {}
                t = time.perf_counter(); a0, _ = F.solve_fast(inst, k, s0); t_plain = time.perf_counter() - t
                t = time.perf_counter(); a1, w1 = solve_merged(inst, k, s1); t_merged = time.perf_counter() - t
                assert a0 == a1, "ANSWER CHANGED BY THE MERGE"
                if a1:
                    assert F.exactly_one_fast(R.fill(inst, w1), k - 1) if k >= 2 else True
                row.append((s0["widest_reachable_set"], s1["widest_reachable_set"], t_plain, t_merged))
            print(f"   base {base_name:5s} level {k}, {m:5d} columns: " +
                  ";  ".join(f"{p} -> {q} ({tp:.2f} s -> {tq:.2f} s)" for p, q, tp, tq in row), flush=True)
