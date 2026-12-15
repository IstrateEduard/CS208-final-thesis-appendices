"""Random instance generators used by the referee's tests (my own encoding, see ref_impl)."""
import random


def rand_level(rng, k, skew):
    if skew == "uniform":
        return rng.randint(1, k)
    if skew == "low":                      # mostly low levels
        return min(k, 1 + int(rng.expovariate(1.0)))
    if skew == "high":
        return max(1, k - int(rng.expovariate(1.0)))
    raise ValueError(skew)


def gen_random_cells(rng, k, n=None, m=None, p_blank=None, digits=None):
    """Every cell independently a blank (random level) or a random written digit."""
    n = n or rng.randint(2, 10)
    m = m or rng.randint(1, 4)
    p = p_blank if p_blank is not None else rng.choice([0.25, 0.4, 0.55, 0.7])
    skew = rng.choice(["uniform", "uniform", "low", "high"])
    pool = digits or list(range(n))

    def cell():
        if rng.random() < p:
            return -rand_level(rng, k, skew)
        return rng.choice(pool)

    cols = [(cell(), cell(), cell()) for _ in range(m)]
    x = rng.random()
    if x < 0.35:
        top = 0
    elif x < 0.6:
        top = 1
    elif x < 0.9:
        top = -rand_level(rng, k, skew)
    else:
        top = rng.randrange(n)             # may be >= 2: outside the paper's model, always "no"
    return n, cols + [(0, 0, top)]


def gen_planted(rng, k, n=None, m=None, p_blank=None, cover=False, edge_digits=False):
    """A correct addition with cells erased.  cover=True: the erased cells receive levels
    so that every level 1..k is used when there are at least k erased cells.
    edge_digits=True: addend digits drawn from {0, 1, n-2, n-1} (many carry coincidences)."""
    n = n or rng.randint(2, 10)
    m = m or rng.randint(1, 4)
    p = p_blank if p_blank is not None else rng.choice([0.3, 0.45, 0.6, 0.8])
    skew = rng.choice(["uniform", "uniform", "low", "high"])
    pool = sorted(set([0, 1 % n, (n - 2) % n, n - 1])) if edge_digits else list(range(n))
    a = [rng.choice(pool) for _ in range(m)]
    b = [rng.choice(pool) for _ in range(m)]
    c = 0
    cols = []
    for i in range(m):
        tot = a[i] + b[i] + c
        cols.append([a[i], b[i], tot % n])
        c = tot // n
    top = c
    cells = [(i, r) for i in range(m) for r in range(3)] + [(m, 2)]
    full = [list(col) for col in cols] + [[0, 0, top]]
    erased = [pos for pos in cells if rng.random() < p]
    levels = [rand_level(rng, k, skew) for _ in erased]
    if cover and len(erased) >= k:
        idx = list(range(len(erased)))
        rng.shuffle(idx)
        for j in range(1, k + 1):
            levels[idx[j - 1]] = j
    for (i, r), lev in zip(erased, levels):
        full[i][r] = -lev
    return n, [tuple(col) for col in full]


def n_blanks(allcols):
    return sum(1 for col in allcols for x in col if x < 0)
