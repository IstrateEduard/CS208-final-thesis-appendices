"""Triage of the 'level-k additive restoration' candidate (exploratory; my own code).

Instance: base n, columns 1..m (column 1 = least significant), each column = (a, b, s) =
(digit of first addend, digit of second addend, digit of the sum), plus the top cell t of the
sum (the paper's boundary column C_{m+1} = (0, 0, alpha)).  A cell is ('d', value) for a fixed
digit or ('b', level) for a blank of level 1..k.
Valid filling:  a_i + b_i + carry_{i-1} = s_i + n * carry_i,  carry_0 = 0,  carry_m = t.

Level-k question (Definition 5 of the paper):
    EXISTS v_k  EXISTS! v_{k-1} ... EXISTS! v_1 :  the filling is valid.
"""
import sys, random, itertools
from functools import lru_cache

def cells_of(inst):
    n, cols, top = inst
    out = []
    for i, col in enumerate(cols):
        for r, c in enumerate(col):
            out.append(((i, r), c))
    out.append((('top', 0), top))
    return out

def valid(inst, val):
    n, cols, top = inst
    carry = 0
    for i, col in enumerate(cols):
        a, b, s = (c[1] if c[0] == 'd' else val[(i, r)] for r, c in enumerate(col))
        tot = a + b + carry
        if tot % n != s:
            return False
        carry = tot // n
    t = top[1] if top[0] == 'd' else val[('top', 0)]
    return carry == t

def brute(inst, k):
    """Direct evaluation of the quantified statement."""
    n = inst[0]
    by_level = {j: [pos for pos, c in cells_of(inst) if c == ('b', j)] for j in range(1, k + 1)}
    def holds(j, val):            # statement starting at level j with all higher levels assigned
        if j == 0:
            return valid(inst, val)
        cnt = 0
        for digits in itertools.product(range(n), repeat=len(by_level[j])):
            v2 = dict(val); v2.update(zip(by_level[j], digits))
            if holds(j - 1, v2):
                cnt += 1
                if j == k:
                    return True
                if cnt > 1:
                    return False
        return cnt == 1 if j < k else False
    return holds(k, {})

# ---------- the capped-count automata tower ----------
def solve_dp(inst, k):
    n, cols, top = inst
    columns = [list(col) for col in cols] + [[('d', 0), ('d', 0), top]]     # boundary column: 0 + 0 + carry = top
    last = len(columns) - 1

    def fills(col, level, fixed):
        """All assignments of the level-`level` blanks of this column (as dict row->digit)."""
        rows = [r for r, c in enumerate(col) if c == ('b', level)]
        for digits in itertools.product(range(n), repeat=len(rows)):
            d = dict(fixed); d.update(zip(rows, digits))
            yield d

    def step1(state, ci, fixed):
        """Level-1 automaton: state = (ways ending with carry 0, ways ending with carry 1), capped at 2."""
        col = columns[ci]
        new = [0, 0]
        for d in fills(col, 1, fixed):
            a, b, s = (c[1] if c[0] == 'd' else d[r] for r, c in enumerate(col))
            for cin in (0, 1):
                if state[cin]:
                    tot = a + b + cin
                    if tot % n == s:
                        cout = tot // n
                        if ci == last and cout != 0:
                            continue
                        new[cout] = min(2, new[cout] + state[cin])
        return (new[0], new[1])

    memo = {}
    def step(j, state, ci, fixed_items):
        key = (j, state, ci, fixed_items)
        if key in memo:
            return memo[key]
        fixed = dict(fixed_items)
        if j == 1:
            res = step1(state, ci, fixed)
        else:
            new = {}
            for d in fills(columns[ci], j, fixed):
                items = tuple(sorted(d.items()))
                for q, cnt in state:
                    q2 = step(j - 1, q, ci, items)
                    new[q2] = min(2, new.get(q2, 0) + cnt)
            res = frozenset(new.items())
        memo[key] = res
        return res

    def init(j):
        return (1, 0) if j == 1 else frozenset({(init(j - 1), 1)})

    def accept(j, state):
        if j == 1:
            return state[0] == 1
        tot = 0
        for q, cnt in state:
            if accept(j - 1, q):
                tot = min(2, tot + cnt)
        return tot == 1

    if k == 1:                                    # plain existence
        reach = {(1, 0)}
        for ci in range(len(columns)):
            reach = {step1(s, ci, {}) for s in reach}
        return any(s[0] > 0 for s in reach)
    reach = {init(k - 1)}
    for ci in range(len(columns)):
        nxt = set()
        for d in fills(columns[ci], k, {}):
            items = tuple(sorted(d.items()))
            for s in reach:
                nxt.add(step(k - 1, s, ci, items))
        reach = nxt
    return any(accept(k - 1, s) for s in reach)

# ---------- the level-2 algorithm as printed in the paper (Section 6.2) ----------
def paper_level2(inst):
    n, cols, top = inst
    columns = [list(col) for col in cols] + [[('d', 0), ('d', 0), top]]
    last = len(columns) - 1
    reach = {0}
    for ci, col in enumerate(columns):
        r2 = [r for r, c in enumerate(col) if c == ('b', 2)]
        r1 = [r for r, c in enumerate(col) if c == ('b', 1)]
        nxt = set()
        for cin in reach:
            for cout in (0, 1):
                if ci == last and cout != 0:
                    continue
                edge = False
                for z in itertools.product(range(n), repeat=len(r2)):
                    ways = 0
                    for y in itertools.product(range(n), repeat=len(r1)):
                        d = dict(zip(r2, z)); d.update(zip(r1, y))
                        a, b, s = (c[1] if c[0] == 'd' else d[r] for r, c in enumerate(col))
                        tot = a + b + cin
                        if tot % n == s and tot // n == cout:
                            ways += 1
                    if ways == 1:
                        edge = True; break
                if edge:
                    nxt.add(cout)
        reach = nxt
    return 0 in reach

def random_instance(rng, k, n, m):
    def cell(maxdigit):
        if rng.random() < 0.45:
            return ('d', rng.randrange(maxdigit))
        return ('b', rng.randint(1, k))
    cols = tuple((cell(n), cell(n), cell(n)) for _ in range(m))
    top = cell(2) if rng.random() < 0.7 else ('d', 0)
    return (n, cols, top)

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    # the hand counterexample to the printed level-2 algorithm: 10_ + 10_ = 2_0 in base 10 (no level-2 blanks)
    ce = (10, ((('b', 1), ('b', 1), ('d', 0)), (('d', 0), ('d', 0), ('b', 1)), (('d', 1), ('d', 1), ('d', 2))), ('d', 0))
    nsol = sum(1 for a in range(10) for b in range(10) for s in range(10)
               if valid(ce, {(0, 0): a, (0, 1): b, (1, 2): s}))
    print(f"hand example 10_ + 10_ = 2_0 (base 10): number of solutions = {nsol}; "
          f"truth 'has a unique solution' = {brute(ce, 2)}; tower DP = {solve_dp(ce, 2)}; printed level-2 algorithm = {paper_level2(ce)}")
    for k in (1, 2, 3, 4):
        bad = yes = tot = 0
        paper_bad = paper_false_pos = paper_false_neg = 0
        for it in range(N if k < 4 else N // 6):
            n = rng.choice([2, 2, 3]) if k >= 3 else rng.choice([2, 3, 4])
            m = rng.randint(1, 3) if k < 4 else rng.randint(1, 2)
            inst = random_instance(rng, k, n, m)
            nblanks = sum(1 for _, c in cells_of(inst) if c[0] == 'b')
            if n ** nblanks > 300000:
                continue
            truth = brute(inst, k)
            got = solve_dp(inst, k)
            tot += 1; yes += truth
            if got != truth:
                bad += 1
                if bad <= 3: print("  DP MISMATCH", k, inst, truth, got)
            if k == 2:
                p = paper_level2(inst)
                if p != truth:
                    paper_bad += 1
                    paper_false_pos += (p and not truth); paper_false_neg += (truth and not p)
        extra = f"; printed level-2 algorithm wrong on {paper_bad} ({paper_false_pos} wrongly 'yes', {paper_false_neg} wrongly 'no')" if k == 2 else ""
        print(f"level {k}: {tot} random instances, {yes} yes-instances, tower-DP mismatches: {bad}{extra}", flush=True)
