"""Round-2 referee: Lemma 4 and its Corollary tested AS STATED.

Lemma 4:   step_j(g, i, u) = T_j(beta_j(x(u)))(g)   for every state g of level j.
  left side : the digit-enumerating step function of Section 4 (round-1 referee's ref_impl.Tower.step)
  right side: my T_j and my pieces of beta_j (section5_impl.py)
  states g  : ALL 9 states for j = 1; for j = 2, 3 a pool of reachable states plus arbitrary
              random functions (the lemma is claimed for every state, reachable or not).
Corollary: the sets R_i of Section 4.4 (computed by enumeration of digits with Tower.step) are
           equal to the sets R_i of Section 5.5 (pieces meeting [x_i+L, x_i+U]), column by column.
"""
import sys, os, random, time
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import section5_impl as S
import ref_impl as RI
from section5_test_abcd import rand_instance, nblanks

rng = random.Random(5)
M = S.Machine()
Q1 = [(a, b) for a in range(3) for b in range(3)]

def random_state(j, pools):
    if j == 1:
        return rng.choice(Q1)
    size = rng.randint(1, 4)
    keys = set()
    while len(keys) < size:
        keys.add(random_state(j - 1, pools) if rng.random() < 0.6 or not pools[j - 1] else rng.choice(pools[j - 1]))
    return frozenset((q, rng.choice([1, 2])) for q in keys)

total = bad = 0
t0 = time.time()
for n in [2, 3, 4, 5, 6, 7]:
    for maxlev in [1, 2, 3, 4]:
        cells = [0] + [-l for l in range(1, maxlev + 1)]
        for pat in product(cells, repeat=3):
            if maxlev > 1 and not any(c == -maxlev for c in pat):
                continue                      # patterns already covered with a smaller maxlev
            for boundary in (False, True):
                if boundary and (pat[0] != 0 or pat[1] != 0):
                    continue
                col = pat
                allcols = [col] if boundary else [col, (0, 0, 0)]
                Tw = RI.Tower(n, allcols, maxlev)
                pools = {1: Q1, 2: [], 3: [], 4: []}
                for j in range(1, maxlev + 1):
                    # all u: digits for the cells of level > j and for the written cells
                    free = [r for r in range(3) if col[r] >= 0 or -col[r] > j]
                    if boundary:
                        free = [r for r in free if r == 2 and col[2] < 0] # addend cells are the written 0
                    opts = [range(n) if r in free else [None] for r in range(3)]
                    if boundary:
                        opts = [[0], [0], (range(n) if (col[2] >= 0 or -col[2] > j) else [None])]
                    ps = S.column_pieces(n, col, j)
                    states = Q1 if j == 1 else [M.init(j)] + [random_state(j, pools) for _ in range(6)]
                    newpool = []
                    us = list(product(*opts))
                    if len(us) > 40:
                        us = rng.sample(us, 40)
                    for u in us:
                        x = sum(v for v in u[:2] if v is not None) - (u[2] if u[2] is not None else 0)
                        beta = S.piece_value(ps, x)
                        for g in states:
                            left = Tw.step(j, g, 0, tuple(u))
                            right = M.T(j, beta, g)
                            total += 1
                            if left != right:
                                bad += 1
                                if bad <= 10:
                                    print("LEMMA 4 FAILS", n, col, "boundary" if boundary else "", "j", j, "u", u, "g", g)
                            newpool.append(right)
                    if j >= 2:
                        pools[j] = list(set(newpool))[:50]
                    elif j == 1:
                        pass
    print("  base", n, "cumulative statements", total, "failures", bad, "%.0fs" % (time.time() - t0), flush=True)
print("Lemma 4 as stated: %d statements (bases 2..7, levels 1..4, ordinary and boundary columns), %d failures" % (total, bad))

# ---- Corollary: the sets R_i -----------------------------------------------------------
def R_sets_sec4(n, allcols, k):
    Tw = RI.Tower(n, allcols, k)
    R = {Tw.init(k - 1)}
    out = []
    for i in range(len(allcols)):
        rows, fills = Tw.local_fillings(i, k)
        R = {Tw.step(k - 1, g, i, Tw.put(Tw.u0[i], rows, w)) for g in R for w in fills}
        out.append(R)
    return out

def R_sets_sec5(n, allcols, k):
    R = {M.init(k - 1)}
    out = []
    for col in allcols:
        x = S.written_sum(col)
        ps = S.column_pieces(n, col, k - 1)
        p, q = S.shape(col, k)
        r, L, U = S.rLU(n, p, q)
        vals = S.values_meeting(ps, x + L, x + U)
        R = {M.T(k - 1, b, g) for g in R for b, _ in vals}
        out.append(R)
    return out

tot = badc = 0; biggest = 0
t0 = time.time()
while tot < 12000 and time.time() - t0 < 300:
    k = rng.randint(2, 5)
    n = rng.randint(2, 11)
    m = rng.randint(1, 5)
    allcols = rand_instance(rng, n, m, k, rng.choice([0.3, 0.5, 0.7]), planted=rng.random() < 0.5)
    if n ** max(sum(1 for c in col if c < 0) for col in allcols) > 1500:
        continue
    A = R_sets_sec4(n, allcols, k); B = R_sets_sec5(n, allcols, k)
    tot += 1
    biggest = max(biggest, max(len(r) for r in A))
    if A != B:
        badc += 1
        if badc <= 10:
            print("COROLLARY FAILS", n, allcols, k)
print("Corollary (the sets R_i, column by column): %d random instances, levels 2..5, bases 2..11: %d with a different set; largest R_i: %d" % (tot, badc, biggest))
