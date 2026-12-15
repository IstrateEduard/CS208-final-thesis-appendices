"""Tests of the three extensions listed in Section 6 of the note ("follow from the same
proof (not tested separately)"): more addends, restricted cells, 'exactly t'.
Each is compared against the literal definition (a1, integer validity) and the
solution-set evaluator (a2).

usage: python3 run_extensions.py <seed> <instances per configuration>
"""
import sys
import time
import random
from ref_impl import bf_literal, bf_grouping, Tower, count_solutions_dp, show


def gen(rng, k, n, m, r, p):
    def cell():
        if rng.random() < p:
            return -rng.randint(1, k)
        return rng.randrange(n)
    cols = [tuple(cell() for _ in range(r + 1)) for _ in range(m)]
    nb = 1
    while n ** nb < r:            # enough boundary columns for a final carry up to r-1
        nb += 1
    for _ in range(nb):
        x = rng.random()
        top = 0 if x < 0.4 else (rng.randrange(n) if x < 0.7 else -rng.randint(1, k))
        cols.append(tuple([0] * r + [top]))
    return cols


def nblanks(allcols):
    return sum(1 for col in allcols for x in col if x < 0)


def main():
    seed = int(sys.argv[1])
    N = int(sys.argv[2])
    rng = random.Random(seed)
    grand_bad = 0
    configs = []
    for r in (3, 4):
        configs.append(("more addends r=%d" % r, dict(r=r, t=1, restrict=False)))
    for t in (2, 3):
        configs.append(("exactly t=%d" % t, dict(r=2, t=t, restrict=False)))
    configs.append(("restricted cells", dict(r=2, t=1, restrict=True)))
    configs.append(("all three together (r=3, t=2, restricted)", dict(r=3, t=2, restrict=True)))
    for name, cfg in configs:
        t0 = time.time()
        tot = yes = bad1 = bad2 = n_a1 = 0
        examples = []
        while tot < N:
            k = rng.randint(1, 4)
            n = rng.randint(2, 6)
            m = rng.randint(1, 3)
            allcols = gen(rng, k, n, m, cfg["r"], rng.choice([0.3, 0.5, 0.7]))
            domains = None
            if cfg["restrict"]:
                domains = {}
                for i, col in enumerate(allcols):
                    for q, x in enumerate(col):
                        if x < 0 and rng.random() < 0.7:
                            size = rng.randint(1, n)
                            domains[(i, q)] = sorted(rng.sample(range(n), size))
            if count_solutions_dp(n, allcols, domains) > 20000:
                continue
            tot += 1
            a2 = bf_grouping(n, allcols, k, t=cfg["t"], domains=domains)
            b = Tower(n, allcols, k, t=cfg["t"], domains=domains).decide()
            if b != a2:
                bad2 += 1
                if len(examples) < 5:
                    examples.append((show(n, allcols), domains, b, a2))
            if n ** nblanks(allcols) <= 3000:
                n_a1 += 1
                a1 = bf_literal(n, allcols, k, t=cfg["t"], domains=domains)
                if a1 != a2:
                    bad1 += 1
            yes += a2
        print("%s: %d instances (%d yes), levels 1-4, bases 2-6, 1-3 columns; literal enumeration on %d, "
              "a1-vs-a2 mismatches %d; tower-vs-definition mismatches %d; %.0fs"
              % (name, tot, yes, n_a1, bad1, bad2, time.time() - t0), flush=True)
        for e in examples:
            print("   EXAMPLE", e, flush=True)
        grand_bad += bad1 + bad2
    print("TOTAL mismatches %d (seed %d)" % (grand_bad, seed), flush=True)


if __name__ == "__main__":
    main()
