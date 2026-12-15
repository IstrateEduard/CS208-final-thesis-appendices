"""Experiment 1: both algorithms against the definition, on random instances.

For each level k = 1..4 random instances are drawn (base uniform in 2..10, 1 to 4 columns, a
mix of written digits and blanks of levels 1..k, small enough for brute force) and these
programs are compared:
    brute_force   - the definition evaluated literally              (bookworm/restoration.py)
    solve         - the algorithm of Section 4 of the note, which tries all digits
    solve_fast    - the algorithm of Section 5 of the note, which never enumerates digits
                    (bookworm/fast.py)
    other         - a brute force and a dynamic programme coded separately by a different AI
                    agent (research/candidates/sweep_scripts/levelk_addition_sanity.py; same
                    idea as `solve`, different code; used when the top cell is a written 0 or 1)
For every yes-answer the filling of the top-level blanks returned by `solve` and by
`solve_fast` is checked against the definition.  The base is drawn uniformly from 2..10 and
the instance is redrawn if it has more than 60,000 fillings in total, so small bases end up
more frequent than large ones.

For level 2, on the instances inside the paper's model (top cell a written 0 or 1), two
published algorithms are run as well:
    printed_level2 - Section 6.2 of the FUN 2026 paper, as printed
    thesis_level2  - proof of Theorem 4.2 of Irino's 2025 master's thesis, without its
                     leading-zero rule

With the word "planted" as third argument the instances are correct additions with some
cells erased (so a valid filling always exists).

usage: python3 bookworm/experiments/crosscheck.py [instances_per_level=20000] [seed=1] [planted]
"""
import os, sys, random, time, importlib.util
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from bookworm.restoration import (make, D, B, blanks, brute_force, brute_exactly_one, is_valid, filling_fits, solve,
                                  printed_level2, thesis_level2, has_unique_solution, count_solutions)
from bookworm.fast import solve_fast, has_unique_solution_fast

spec = importlib.util.spec_from_file_location("other", os.path.join(ROOT, "research", "candidates", "sweep_scripts", "levelk_addition_sanity.py"))
other = importlib.util.module_from_spec(spec)
spec.loader.exec_module(other)

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
PLANTED = len(sys.argv) > 3 and sys.argv[3] == "planted"
t0 = time.time()


def random_instance(k):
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


total_bad = 0
for k in (1, 2, 3, 4):
    done = yes = bad = bad_fast = other_checked = other_bad = widest = pieces = 0
    in_model = pr_yes = pr_no = th_yes = th_no = 0
    uniq_bad = witnesses = bad_witness = 0
    target = N if k < 4 else N // 4
    while done < target:
        inst = random_instance(k)
        if inst[0] ** len(blanks(inst)) > 60000:
            continue
        truth = brute_force(inst, k)
        st = {}
        got, witness = solve(inst, k, st)
        st_fast = {}
        got_fast, witness_fast = solve_fast(inst, k, st_fast)
        widest = max(widest, st["widest_reachable_set"], st_fast["widest_reachable_set"])
        pieces = max(pieces, st_fast["max_pieces"])
        done += 1
        yes += truth
        if got != truth:
            bad += 1
            print("MISMATCH solve vs definition", k, inst, flush=True)
        if got_fast != truth:
            bad_fast += 1
            print("MISMATCH solve_fast vs definition", k, inst, flush=True)
        for w in (witness, witness_fast):
            if truth and w is not None:
                witnesses += 1
                good = filling_fits(inst, w, k) and (is_valid(inst, w) if k == 1 else brute_exactly_one(inst, k - 1, w))
                if not good:
                    bad_witness += 1
                    print("BAD FILLING", k, inst, w, flush=True)
        top = inst[2]
        model = top[0] == "d" and top[1] in (0, 1)
        if model and k >= 2:
            cols = [tuple((0, c[1]) if c[0] == "d" else (c[1], 0) for c in col) for col in inst[1]]
            other_checked += 1
            if other.brute(cols, inst[0], top[1], k) != truth or other.dp(cols, inst[0], top[1], k) != truth:
                other_bad += 1
                print("MISMATCH with the separately coded programs", k, inst, flush=True)
        if k == 1:
            u = count_solutions(inst) == 1
            if has_unique_solution(inst) != u or has_unique_solution_fast(inst) != u:
                uniq_bad += 1
        if k == 2 and model:
            in_model += 1
            p, t = printed_level2(inst), thesis_level2(inst)
            pr_yes += (p and not truth); pr_no += (truth and not p)
            th_yes += (t and not truth); th_no += (truth and not t)
    line = (f"level {k}: {done} instances ({yes} yes, {done-yes} no); mismatches with the definition: solve {bad}, "
            f"solve_fast {bad_fast}; returned fillings checked by the definition: {witnesses}, wrong: {bad_witness}; "
            f"largest state set kept: {widest}; most intervals for one column: {pieces}")
    if k >= 2:
        line += f"; separately coded programs compared on {other_checked}, mismatches: {other_bad}"
    if k == 1:
        line += f"; uniqueness tests (both) vs exact count, mismatches: {uniq_bad}"
    print(line, flush=True)
    if k == 2:
        print(f"         level-2 instances inside the paper's model (top cell a written 0 or 1): {in_model}; "
              f"algorithm printed in the FUN paper: {pr_yes} wrong yes, {pr_no} wrong no; "
              f"algorithm of the 2025 thesis (literal reading, paper's model): {th_yes} wrong yes, {th_no} wrong no", flush=True)
    total_bad += bad + bad_fast + other_bad + uniq_bad + bad_witness
print(f"instances: {'correct additions with erased cells' if PLANTED else 'random cells'}   "
      f"total mismatches of the two algorithms of the note: {total_bad}   time: {time.time()-t0:.0f}s")
