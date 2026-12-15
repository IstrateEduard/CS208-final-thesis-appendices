"""Round 3 / code lens, tests B to F (random instances).

mode small   B: bases 2..7, levels 1..5, against the definition (my_brute, bf_grouping of the
                round-1 referee, and on a subsample my_literal); fillings checked by my own code.
mode mid     C: bases 11..80, levels 1..4, against the round-1 referee's digit-enumerating
                Tower (ref_impl.tower_decide); fillings checked by that Tower (level 1: integers).
mode huge    D: dense instances, bases 10^6, 10^18, random 60-bit, 2^1024 + small, 2^2000 + small,
                levels 1..5, against section5_impl.solve5; fillings checked by statement5
                (level 1: integer arithmetic), and their filling by exactly_one_fast.
mode level1  E: level-1-only instances built for the level-1 filling (see gen_level1), all bases
                incl. beyond float range, against my own exact digit-free count (my_count),
                filling checked by integer arithmetic; also uniqueness tests.
mode affine  F: edge-digit instances at a huge base against the SAME pattern at a moderate base
                (digits near n mapped to digits near n'), decided there by the round-1 Tower.

usage: python3 code_test_random.py mode per_worker [seed0]
"""
import sys, time, random
from multiprocessing import Pool
import code_common as C

mode = sys.argv[1]
PER = int(sys.argv[2])
SEED0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
WORKERS = 4      # pool size (second attempt: at most 4 workers)
NSEEDS = 40      # seeds (the level is seed % 5, % 4 or % 3), 8 for mode level1


def new_res():
    return dict(n=0, yes=0, bad=0, bad2=0, fills=0, bad_fill=0, bad_cross=0, bad_unique=0, lit=0, bad_lit=0,
                max_pieces=0, widest=0, examples=[])


def note(res, *e):
    if len(res["examples"]) < 6:
        res["examples"].append(e)


def run_fast(res, n, cols, k):
    inst = C.to_inst(n, cols)
    st = {}
    got, w = C.projfast.solve_fast(inst, k, st)
    res["max_pieces"] = max(res["max_pieces"], st["max_pieces"])
    res["widest"] = max(res["widest"], st["widest_reachable_set"])
    if not got and w is not None:
        res["bad_fill"] += 1
        note(res, "nonnull filling on no", n, cols, k)
    return inst, got, w


# ---------------------------------------------------------------------------------- B
def work_small(seed):
    rng = random.Random(seed)
    res = new_res()
    k = 1 + seed % 5
    while res["n"] < PER:
        n = rng.choice([2, 2, 3, 3, 4, 5, 6, 7])
        m = rng.randint(1, 4)
        cols = C.rand_instance(rng, n, m, k, rng.choice([0.2, 0.4, 0.6]), planted=rng.random() < 0.5)
        if C.n_fillings(n, cols) > 40000:
            continue
        truth = C.my_brute(n, cols, k)
        res["n"] += 1
        res["yes"] += truth
        if C.ref.bf_grouping(n, cols, k) != truth:
            res["bad2"] += 1
            note(res, "bf_grouping differs from my_brute", n, cols, k)
        if C.n_fillings(n, cols) <= 600:
            res["lit"] += 1
            if C.my_literal(n, cols, k) != truth:
                res["bad_lit"] += 1
                note(res, "my_literal differs from my_brute", n, cols, k)
        inst, got, w = run_fast(res, n, cols, k)
        if got != truth:
            res["bad"] += 1
            note(res, "ANSWER", n, cols, k, got, truth)
        if got:
            res["fills"] += 1
            if not C.check_filling(n, cols, k, w, C.oracle_brute):
                res["bad_fill"] += 1
                note(res, "FILLING", n, cols, k, w)
        # restoration.solve as well (its filling uses back-pointers now)
        got2, w2 = C.proj.solve(inst, k)
        if got2 != truth or (got2 and not C.check_filling(n, cols, k, w2, C.oracle_brute)):
            res["bad_cross"] += 1
            note(res, "restoration.solve", n, cols, k, got2, w2)
        if C.projfast.exactly_one_fast(inst, k) != C.my_statement(n, cols, k):
            res["bad_unique"] += 1
            note(res, "exactly_one_fast", n, cols, k)
    return res


# ---------------------------------------------------------------------------------- C
def work_mid(seed):
    rng = random.Random(seed)
    res = new_res()
    k = 1 + seed % 4
    while res["n"] < PER:
        n = rng.randint(11, 80)
        m = rng.randint(1, 5)
        cols = C.rand_instance(rng, n, m, k, rng.choice([0.3, 0.5, 0.7]), planted=rng.random() < 0.5,
                               edge=rng.random() < 0.3)
        cost = sum(n ** sum(1 for x in col if x < 0) for col in cols)
        if cost > 120000:
            continue
        truth = C.ref.tower_decide(n, cols, k)
        res["n"] += 1
        res["yes"] += truth
        inst, got, w = run_fast(res, n, cols, k)
        if got != truth:
            res["bad"] += 1
            note(res, "ANSWER", n, cols, k, got, truth)
        if got:
            res["fills"] += 1
            if not C.check_filling(n, cols, k, w, C.oracle_tower):
                res["bad_fill"] += 1
                note(res, "FILLING", n, cols, k, w)
        if k == 1 and C.my_count(n, cols) is not None:
            if (C.my_count(n, cols) > 0) != truth:
                res["bad2"] += 1
                note(res, "my_count differs from the Tower", n, cols)
    return res


# ---------------------------------------------------------------------------------- D
def huge_base(rng):
    c = rng.randrange(5)
    if c == 0:
        return 10 ** 6
    if c == 1:
        return 10 ** 18
    if c == 2:
        return rng.getrandbits(60) | (1 << 59)
    if c == 3:
        return 2 ** 1024 + rng.randrange(1000)
    return 2 ** 2000 + rng.randrange(1000)


def work_huge(seed):
    rng = random.Random(seed)
    res = new_res()
    k = 1 + seed % 5
    while res["n"] < PER:
        n = huge_base(rng)
        m = rng.randint(1, 12)
        cols = C.rand_instance(rng, n, m, k, rng.choice([0.15, 0.3, 0.5, 0.65]), planted=rng.random() < 0.5,
                               edge=rng.random() < 0.6)
        theirs, w2 = C.s5.solve5(n, cols, k, witness=True)
        res["n"] += 1
        res["yes"] += theirs
        inst, got, w = run_fast(res, n, cols, k)
        if got != theirs:
            res["bad"] += 1
            note(res, "ANSWER", n, cols, k, got, theirs)
            continue
        if got:
            res["fills"] += 1
            if not C.check_filling(n, cols, k, w, C.oracle_s5):
                res["bad_fill"] += 1
                note(res, "FILLING", n, cols, k, w)
            filled = C.to_inst(n, C.apply(cols, w2))
            ok2 = C.projfast.exactly_one_fast(filled, k - 1) if k >= 2 else C.valid_int(n, C.apply(cols, w2))
            if not ok2:
                res["bad_cross"] += 1
                note(res, "their filling rejected by exactly_one_fast", n, cols, k, w2)
        if C.projfast.exactly_one_fast(inst, k) != C.s5.statement5(n, cols, k):
            res["bad_unique"] += 1
            note(res, "exactly_one_fast", n, cols, k)
        if k == 1:
            cnt = C.my_count(n, cols)
            if (cnt > 0) != got:
                res["bad2"] += 1
                note(res, "my_count", n, cols)
    return res


# ---------------------------------------------------------------------------------- E
def gen_level1(rng, n):
    """Level-1-only instance aimed at the level-1 filling."""
    m = rng.randint(1, 10)
    edge = [0, 1, 2, n - 3, n - 2, n - 1]
    def dig():
        return rng.choice(edge) % n if rng.random() < 0.6 else rng.randrange(n)
    style = rng.randrange(6)
    cols = []
    for i in range(m):
        if style == 0:                       # three level-1 blanks everywhere
            col = (-1, -1, -1)
        elif style == 1:                     # both carry-in values possible: one addend and the sum blank
            col = rng.choice([(-1, dig(), -1), (dig(), -1, -1), (-1, -1, dig()), (-1, -1, -1)])
        elif style == 2:                     # forced carries: a + b written, sum blank / sum written, one addend blank
            col = rng.choice([(dig(), dig(), -1), (-1, dig(), dig()), (dig(), -1, dig())])
        else:                                # anything
            col = tuple(-1 if rng.random() < rng.choice([0.3, 0.6, 0.9]) else dig() for _ in range(3))
        cols.append(col)
    top = -1 if rng.random() < 0.5 else rng.choice([0, 1, dig()])
    cols.append((0, 0, top))
    return cols


def work_level1(seed):
    rng = random.Random(seed)
    res = new_res()
    while res["n"] < PER:
        c = rng.randrange(8)
        n = [rng.randint(2, 9), rng.randint(10, 80), 10 ** 6, 10 ** 18, rng.getrandbits(60) | (1 << 59),
             2 ** 1024 + rng.randrange(1000), 2 ** 2000 + rng.randrange(1000), 10 ** 400 + rng.randrange(10)][c]
        cols = gen_level1(rng, n)
        cnt = C.my_count(n, cols)
        truth = cnt > 0
        res["n"] += 1
        res["yes"] += truth
        inst, got, w = run_fast(res, n, cols, 1)
        if got != truth:
            res["bad"] += 1
            note(res, "ANSWER", n, cols, got, truth)
        if got:
            res["fills"] += 1
            if not C.check_filling(n, cols, 1, w, None):
                res["bad_fill"] += 1
                note(res, "FILLING", n, cols, w)
        if C.s5.solve5(n, cols, 1) != truth:
            res["bad2"] += 1
            note(res, "section5_impl differs from my_count", n, cols)
        u = C.projfast.exactly_one_fast(inst, 1)
        u2 = C.projfast.solve_fast(inst, 2)[0]          # level 2 without level-2 blanks = uniqueness
        if u != (cnt == 1) or u2 != (cnt == 1):
            res["bad_unique"] += 1
            note(res, "uniqueness", n, cols, u, u2, cnt)
        if n <= 9 and C.n_fillings(n, cols) <= 20000:
            res["lit"] += 1
            if len(C.my_solutions(n, cols)) != cnt:
                res["bad_lit"] += 1
                note(res, "my_count differs from enumeration", n, cols)
    return res


# ---------------------------------------------------------------------------------- F
def work_affine(seed):
    rng = random.Random(seed)
    res = new_res()
    k = 2 + seed % 3
    while res["n"] < PER:
        n = huge_base(rng)
        n2 = rng.choice([37, 41, 43])
        m = rng.randint(1, 5)
        offs = [0, 1, 2, -3, -2, -1]
        pat = []
        for _ in range(m):
            pat.append(tuple(("d", rng.choice(offs)) if rng.random() < 0.55 else ("b", rng.randint(1, k)) for _ in range(3)))
        r = rng.random()
        top = ("d", 0) if r < 0.3 else ("d", 1) if r < 0.5 else ("d", rng.choice(offs)) if r < 0.6 else ("b", rng.randint(1, k))
        if sum(n2 ** sum(1 for c in col if c[0] == "b") for col in pat) > 110000:
            continue

        def build(base):
            cols = [tuple((c[1] % base) if c[0] == "d" else -c[1] for c in col) for col in pat]
            t = (top[1] % base) if top[0] == "d" else -top[1]
            return cols + [(0, 0, t)]

        cols_big, cols_small = build(n), build(n2)
        truth = C.ref.tower_decide(n2, cols_small, k)
        res["n"] += 1
        res["yes"] += truth
        inst, got, w = run_fast(res, n, cols_big, k)
        if got != truth:
            res["bad"] += 1
            note(res, "ANSWER", n, n2, cols_small, k, got, truth)
        if got:
            res["fills"] += 1
            if not C.check_filling(n, cols_big, k, w, C.oracle_s5):
                res["bad_fill"] += 1
                note(res, "FILLING", n, cols_big, k, w)
    return res


if __name__ == "__main__":
    t0 = time.time()
    fn = dict(small=work_small, mid=work_mid, huge=work_huge, level1=work_level1, affine=work_affine)[mode]
    seeds = [SEED0 + i for i in range(NSEEDS if mode in ("small", "huge", "mid", "affine") else 8)]
    tot = None
    perk = {}
    with Pool(WORKERS) as pool:
        for seed, r in zip(seeds, pool.imap(fn, seeds)):
            key = (1 + seed % 5) if mode in ("small", "huge") else (1 + seed % 4) if mode == "mid" else (2 + seed % 3) if mode == "affine" else 1
            d = perk.setdefault(key, new_res())
            for kk in r:
                if kk in ("max_pieces", "widest"):
                    d[kk] = max(d[kk], r[kk])
                else:
                    d[kk] = d[kk] + r[kk]
    grand = 0
    for key in sorted(perk):
        ex = perk[key].pop("examples")
        grand += perk[key]["n"]
        print(f"mode {mode}, level {key}: {perk[key]}", flush=True)
        for e in ex[:6]:
            print("   EXAMPLE", e, flush=True)
    print(f"mode {mode}: {grand} instances, time {time.time()-t0:.0f}s", flush=True)
