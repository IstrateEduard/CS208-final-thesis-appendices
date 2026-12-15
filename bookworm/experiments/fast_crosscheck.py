"""Experiment 4: the digit-free algorithm (bookworm/fast.py) against everything else.

Part 2  random instances small enough for brute force (base uniform in 2..10 before rejecting
        instances with more than 60,000 fillings, 1-4 columns, levels 1-4): solve_fast against
        the definition; every returned filling is checked by the definition.
Part 3  random instances with larger bases (11-60, 1-6 columns, levels 1-4), too big for brute
        force: solve_fast against restoration.solve (which enumerates digits); every returned
        filling is checked with restoration.exactly_one_statement (the Section 4 algorithm).
Part 4  huge bases (10^9, 10^18, 10^30, 2^1100 + 1) with 100 and 2,000 columns and few blanks:
        timing, and instances whose answer is known by construction.
Part 5  huge bases with MANY blanks of all levels (dense instances): solve_fast against an
        implementation of Section 5 written separately by a reviewer
        (research/bookworm/verification/round2/section5_impl.py).  The two programs must give
        the same answer, and each one's filling must be accepted by the other.
(Part 1, the exhaustive small instances, is experiment 2: exhaustive_small.py.)

usage: python3 bookworm/experiments/fast_crosscheck.py [random_instances_per_level=10000] [seed=3]
"""
import os, sys, random, time, importlib.util
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from bookworm.restoration import (make, D, B, blanks, brute_force, brute_exactly_one, is_valid, filling_fits, solve,
                                  fill, exactly_one_statement, all_columns)
from bookworm.fast import solve_fast, exactly_one_fast

N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 3)
t_all = time.time()
total_bad = 0


def random_instance(k, bases, max_m, planted, p_digit=None):
    base = rng.choice(bases)
    m = rng.randint(1, max_m)
    if p_digit is None:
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


# ---------------- Part 2 ----------------
t0 = time.time()
for k in (1, 2, 3, 4):
    done = yes = bad = wit = bad_wit = widest = pieces = 0
    target = N if k < 4 else N // 4
    while done < target:
        inst = random_instance(k, list(range(2, 11)), 4, planted=(done % 2 == 0))
        if inst[0] ** len(blanks(inst)) > 60000:
            continue
        truth = brute_force(inst, k)
        st = {}
        got, w = solve_fast(inst, k, st)
        widest = max(widest, st["widest_reachable_set"]); pieces = max(pieces, st["max_pieces"])
        done += 1
        yes += truth
        if got != truth:
            bad += 1
            print("PART 2 MISMATCH", k, inst, flush=True)
        if got:
            wit += 1
            if not (filling_fits(inst, w, k) and (is_valid(inst, w) if k == 1 else brute_exactly_one(inst, k - 1, w))):
                bad_wit += 1
                print("PART 2 BAD FILLING", k, inst, w, flush=True)
    print(f"Part 2, level {k}: {done} instances ({yes} yes); mismatches with the definition: {bad}; "
          f"returned fillings checked by the definition: {wit}, wrong: {bad_wit}; "
          f"largest state set kept: {widest}; most intervals for one column: {pieces}", flush=True)
    total_bad += bad + bad_wit
print(f"Part 2 time: {time.time()-t0:.0f}s", flush=True)

# ---------------- Part 3 ----------------
t0 = time.time()
for k in (1, 2, 3, 4):
    done = yes = bad = wit = bad_wit = widest = pieces = 0
    target = min(N // 2, 1500) if k < 4 else min(N // 8, 400)
    while done < target:
        inst = random_instance(k, list(range(11, 61)), 6, planted=(done % 2 == 0))
        st_slow, st = {}, {}
        slow, _ = solve(inst, k, st_slow)
        got, w = solve_fast(inst, k, st)
        widest = max(widest, st["widest_reachable_set"], st_slow["widest_reachable_set"]); pieces = max(pieces, st["max_pieces"])
        done += 1
        yes += slow
        if got != slow:
            bad += 1
            print("PART 3 MISMATCH", k, inst, flush=True)
        if got:
            wit += 1
            good = filling_fits(inst, w, k) and (exactly_one_statement(fill(inst, w), k - 1) if k >= 2 else is_valid(inst, w))
            if not good:
                bad_wit += 1
                print("PART 3 BAD FILLING", k, inst, w, flush=True)
    print(f"Part 3, level {k}: {done} instances with bases 11-60 ({yes} yes); mismatches with the digit-enumerating "
          f"algorithm: {bad}; returned fillings checked (by the Section 4 algorithm; at level 1 by the rules): {wit}, "
          f"wrong: {bad_wit}; largest state set kept: {widest}; most intervals for one column: {pieces}", flush=True)
    total_bad += bad + bad_wit
print(f"Part 3 time: {time.time()-t0:.0f}s", flush=True)

# ---------------- Part 4 ----------------
for base, name in ((10 ** 9, "10^9"), (10 ** 18, "10^18"), (10 ** 30, "10^30"), (2 ** 1100 + 1, "2^1100+1")):
    for k in (2, 3):
        for m in (100, 2000):
            a = [rng.randrange(base) for _ in range(m)]
            b = [rng.randrange(base) for _ in range(m)]
            cols, carry = [], 0
            for i in range(m):
                total = a[i] + b[i] + carry
                digits = (a[i], b[i], total % base)
                carry = total // base
                cols.append(tuple(D(v) if rng.random() < 1 - 2.0 / m else B(rng.randint(1, k)) for v in digits))
            inst = make(base, cols, D(carry))
            st = {}
            t = time.time()
            got, w = solve_fast(inst, k, st)
            dt = time.time() - t
            ok = (not got) or (filling_fits(inst, w, k) and exactly_one_fast(fill(inst, w), k - 1))
            # known answers (both are uniqueness tests, i.e. level-2 questions without level-2 blanks):
            # every sum digit erased, addends written: exactly one solution -> yes
            cols_b, carry = [], 0
            for i in range(m):
                total = a[i] + b[i] + carry
                carry = total // base
                cols_b.append((D(a[i]), D(b[i]), B(1)))
            got_b = solve_fast(make(base, cols_b, D(carry)), 2)[0]
            # additionally one addend digit and the top cell erased: many solutions -> no
            cols_c = list(cols_b)
            cols_c[m // 2] = (B(1), cols_c[m // 2][1], B(1))
            got_c = solve_fast(make(base, cols_c, B(1)), 2)[0]
            good = ok and got_b is True and got_c is False
            total_bad += (not good)
            print(f"Part 4: base {name}, level {k}, {m:4d} columns: {dt:6.3f}s, answer {got!s:5}, "
                  f"filling consistent: {ok}, known-yes uniqueness test: {got_b}, known-no uniqueness test: {got_c}  "
                  f"{'OK' if good else 'PROBLEM'}", flush=True)

# ---------------- Part 5 ----------------
ref_path = os.path.join(ROOT, "research", "bookworm", "verification", "round2", "section5_impl.py")
if os.path.exists(ref_path):
    spec = importlib.util.spec_from_file_location("section5_impl", ref_path)
    ref = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ref)

    def to_ref(inst):
        return [tuple(c[1] if c[0] == "d" else -c[1] for c in col) for col in all_columns(inst)]

    t0 = time.time()
    for k in (1, 2, 3, 4, 5):
        done = yes = bad = cross_bad = pieces = widest = 0
        target = max(200, N // 5) if k < 5 else max(100, N // 20)
        while done < target:
            choice = rng.random()
            if choice < 0.25:
                bases = [10 ** 6, 10 ** 12, 10 ** 18]
            elif choice < 0.5:
                bases = [rng.getrandbits(60) | (1 << 59) | 1]
            elif choice < 0.75:
                bases = [2 ** 1100 + rng.randrange(1000)]
            else:
                bases = [rng.randint(61, 5000)]
            inst = random_instance(k, bases, 12, planted=(done % 2 == 0), p_digit=rng.choice([0.2, 0.4, 0.6]))
            if rng.random() < 0.3:                      # push written digits to the edges of the digit range
                base = inst[0]
                edge = [0, 1, base - 2, base - 1]
                cols = [tuple(D(rng.choice(edge)) if c[0] == "d" else c for c in col) for col in inst[1]]
                inst = make(base, cols, inst[2])
            st = {}
            mine, w = solve_fast(inst, k, st)
            pieces = max(pieces, st["max_pieces"]); widest = max(widest, st["widest_reachable_set"])
            rc = to_ref(inst)
            theirs, w2 = ref.solve5(inst[0], rc, k, witness=True)
            done += 1
            yes += mine
            if mine != theirs:
                bad += 1
                print("PART 5 MISMATCH", k, inst, flush=True)
            elif mine:
                ok1 = filling_fits(inst, w, k) and ref.statement5(inst[0], ref.apply_filling(rc, w), k - 1)   # my filling, their check
                filled = fill(inst, w2)
                ok2 = filling_fits(inst, w2, k) and (exactly_one_fast(filled, k - 1) if k >= 2 else is_valid(filled, {}))  # their filling, my check
                if not (ok1 and ok2):
                    cross_bad += 1
                    print("PART 5 BAD FILLING", k, inst, flush=True)
        print(f"Part 5, level {k}: {done} dense instances with bases from 61 to above 2^1100 ({yes} yes); "
              f"disagreements with the reviewer's implementation: {bad}; fillings rejected by the other program: {cross_bad}; "
              f"largest state set kept: {widest}; most intervals for one column: {pieces}", flush=True)
        total_bad += bad + cross_bad
    print(f"Part 5 time: {time.time()-t0:.0f}s", flush=True)
else:
    print("Part 5 skipped: the reviewer's implementation was not found", flush=True)
print(f"total problems: {total_bad}   total time: {time.time()-t_all:.0f}s")
