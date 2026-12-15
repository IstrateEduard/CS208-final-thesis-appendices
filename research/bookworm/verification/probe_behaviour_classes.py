"""Probe for the open point 'running time polynomial in log n' (Section 6 of the note).

step_j(g, i, u) depends on the digits u only through a 'behaviour' of the column:
  beta_0(all digits)  = the set of carry pairs (c, c') the filled column allows;
  beta_j(u)           = for every behaviour b of level j-1, the number (capped at 2) of
                        local fillings w of level j with beta_{j-1}(u, w) = b.
(This uses identity (1) of the note for products as well as sums.)  If the number of
distinct behaviours of the top-level local fillings stays bounded when the base grows,
the n^3 enumeration per column can in principle be replaced by a constant number of
classes whose sizes are counted arithmetically.  This script only COUNTS the classes for
growing bases; it proves nothing.

usage: python3 probe_behaviour_classes.py
"""
from itertools import product
import random


def behaviours(n, col, k):
    """number of distinct beta_{k-1}(u) over the local fillings u of level k"""
    def beta(j, digits):
        rows = [r for r in range(3) if col[r] == -j] if j >= 1 else []
        if j == 0:
            a, b, s = digits
            return frozenset((c, c2) for c in (0, 1) for c2 in (0, 1) if a + b + c == s + n * c2)
        cnt = {}
        d = list(digits)
        for w in product(range(n), repeat=len(rows)):
            for r, v in zip(rows, w):
                d[r] = v
            b = beta(j - 1, tuple(d))
            cnt[b] = min(2, cnt.get(b, 0) + 1)
        return frozenset(cnt.items())

    rows = [r for r in range(3) if col[r] == -k]
    seen = set()
    d = [x if x >= 0 else None for x in col]
    for u in product(range(n), repeat=len(rows)):
        for r, v in zip(rows, u):
            d[r] = v
        seen.add(beta(k - 1, tuple(d)))
    return len(seen)


def main():
    rng = random.Random(1)
    bases = (4, 8, 16, 32, 64)
    for k in (2, 3):
        worst = {n: 0 for n in bases}
        npat = 0
        for types in product(range(0, k + 1), repeat=3):
            if k not in types:
                continue                       # no top-level cell: a single behaviour
            if sum(1 for t in types if t > 0) == 3 and max(bases) ** 3 > 300000 and types.count(k) == 3:
                pass
            npat += 1
            for trial in range(4):
                frac = [rng.random() for _ in range(3)]      # written digits scale with the base
                for n in bases:
                    col = tuple(-t if t > 0 else int(frac[r] * n) for r, t in enumerate(types))
                    if types.count(k) == 3 and n > 16:
                        continue                              # n^3 fillings: skip the largest bases
                    worst[n] = max(worst[n], behaviours(n, col, k))
        print("level %d: %d column patterns with a level-%d cell, 4 random choices of the written digits each; "
              "largest number of distinct behaviours of the level-%d local fillings, by base: %s"
              % (k, npat, k, k, ", ".join("n=%d: %d" % (n, worst[n]) for n in bases)), flush=True)


if __name__ == "__main__":
    main()
