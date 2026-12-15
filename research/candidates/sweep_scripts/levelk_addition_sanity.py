"""Quick sanity test (NOT a proof): level-k additive 'bookworm' restoration.
Instance: m columns (least significant first), each column = 3 cells (addend1, addend2, sum).
Each cell has a type in 0..k (0 = fixed digit, j>=1 = blank of type j). Base n. Carry-in 0, required final carry-out alpha.
Level-k question:  EXISTS v_k  EXISTS! v_{k-1} ... EXISTS! v_1 : the addition is correct.
Compare brute force against a column-by-column DP whose states are nested capped counters."""
import itertools, random, sys

def brute(cols, n, alpha, k):
    cells = [(i, r) for i in range(len(cols)) for r in range(3)]
    def valid(val):
        c = 0
        for i in range(len(cols)):
            a, b, s = val[(i, 0)], val[(i, 1)], val[(i, 2)]
            t = a + b + c
            if t % n != s: return False
            c = t // n
        return c == alpha
    fixed = {(i, r): cols[i][r][1] for (i, r) in cells if cols[i][r][0] == 0}
    by_type = {j: [(i, r) for (i, r) in cells if cols[i][r][0] == j] for j in range(1, k + 1)}
    def h(j, val):
        # truth of  EXISTS! v_j ... EXISTS! v_1  given values of types > j   (j = 0: validity)
        if j == 0: return valid(val)
        cnt = 0
        for combo in itertools.product(range(n), repeat=len(by_type[j])):
            v2 = dict(val); v2.update(zip(by_type[j], combo))
            if h(j - 1, v2):
                cnt += 1
                if cnt > 1: return False
        return cnt == 1
    for combo in itertools.product(range(n), repeat=len(by_type[k])):
        v = dict(fixed); v.update(zip(by_type[k], combo))
        if h(k - 1, v): return True
    return False

def dp(cols, n, alpha, k, stats=None):
    # level-0 object: carry (int).  level-j object: frozenset of (level-(j-1) object, capped count)
    def step(j, obj, col, val):
        # val: dict r -> digit for cells of type 0 or type > j in this column
        if j == 0:
            t = val[0] + val[1] + obj
            return (t // n) if t % n == val[2] else None
        mine = [r for r in range(3) if col[r][0] == j]
        out = {}
        for sub, cnt in obj:
            for combo in itertools.product(range(n), repeat=len(mine)):
                v2 = dict(val); v2.update(zip(mine, combo))
                nxt = step(j - 1, sub, col, v2)
                if nxt is None or (j - 1 >= 1 and len(nxt) == 0): continue
                out[nxt] = min(2, out.get(nxt, 0) + cnt)
        return frozenset(out.items())
    def acc(j, obj):
        if j == 0: return obj == alpha
        return sum(cnt for sub, cnt in obj if acc(j - 1, sub)) == 1
    init = 0
    for j in range(1, k): init = frozenset([(init, 1)])
    reach = {init}
    for col in cols:
        top = [r for r in range(3) if col[r][0] == k]
        base = {r: col[r][1] for r in range(3) if col[r][0] == 0}
        new = set()
        for obj in reach:
            for combo in itertools.product(range(n), repeat=len(top)):
                v = dict(base); v.update(zip(top, combo))
                new.add(step(k - 1, obj, col, v))
        reach = new
        if stats is not None: stats.append(len(reach))
    return any(acc(k - 1, o) for o in reach)

def rand_instance(m, n, k, rng):
    cols = []
    for _ in range(m):
        cols.append(tuple((rng.choice([0, 0] + list(range(1, k + 1))), rng.randrange(n)) for _ in range(3)))
    return cols, rng.randrange(2)

if __name__ == '__main__':
    rng = random.Random(12345)
    for k, n, m, trials in [(2, 2, 3, 1500), (2, 3, 3, 600), (3, 2, 3, 1500), (3, 3, 3, 400), (4, 2, 3, 600), (3, 2, 4, 300)]:
        bad = 0; yes = 0
        for _ in range(trials):
            cols, alpha = rand_instance(m, n, k, rng)
            b = brute(cols, n, alpha, k); d = dp(cols, n, alpha, k)
            yes += b; bad += (b != d)
        print(f'k={k} base={n} columns={m}: {trials} random instances, {yes} yes-instances, mismatches={bad}')
    # growth of the number of reachable DP states on longer instances (no brute force)
    for k in (2, 3):
        mx = 0
        for _ in range(40):
            cols, alpha = rand_instance(30, 3, k, rng); st = []
            dp(cols, 3, alpha, k, st); mx = max(mx, max(st))
        print(f'k={k} base=3, 30 columns: max reachable DP states per layer over 40 instances = {mx}')
    # the example on which the level-2 graph algorithm as printed in the paper seems to answer yes
    cols = [((1, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]
    print('example y1+y2=0 / 0+0=z, base 10, no type-2 blanks: brute =', brute(cols, 10, 0, 2), ' dp =', dp(cols, 10, 0, 2))
