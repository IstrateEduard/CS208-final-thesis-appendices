"""Direct numerical test of Lemma 1, Lemma 2, Lemma 3 and of the claim
R_i = { run_{k-1}(V, i) : V } (Section 4.3 and 4.4 of the note), statement by statement,
at EVERY column index i (not only at the end), on random small instances.

usage: python3 run_lemmas.py <seed> <number of instances>
"""
import sys
import random
import time
from itertools import product
from collections import Counter
from ref_impl import Tower, bf_literal, blank_positions, show
from gen import gen_random_cells, gen_planted, n_blanks

MAX_U = 48          # at most this many assignments U are tried per (instance, level)


def all_or_sample(rng, n, positions, limit):
    """assignments to `positions`: all of them if few, otherwise a random sample"""
    total = n ** len(positions)
    if total <= limit:
        for vals in product(range(n), repeat=len(positions)):
            yield dict(zip(positions, vals))
    else:
        for _ in range(limit):
            yield {p: rng.randrange(n) for p in positions}


def substitute(allcols, V):
    out = [list(col) for col in allcols]
    for (i, r), v in V.items():
        out[i][r] = v
    return [tuple(col) for col in out]


def end_carry(n, cells, upto, last_index):
    """Carries determined by the digits of columns 0..upto-1, written independently of
    Tower.allows:  a + b + c = s + n c'  with c' in {0,1}; in the boundary column c' = 0.
    Returns the final carry or None if some column allows nothing."""
    c = 0
    for h in range(upto):
        col = cells[h]
        diff = sum(col[:-1]) + c - col[-1]
        if diff == 0:
            c2 = 0
        elif diff == n:
            c2 = 1
        else:
            return None
        if h == last_index and c2 != 0:
            return None
        c = c2
    return c


def main():
    seed = int(sys.argv[1])
    N = int(sys.argv[2])
    rng = random.Random(seed)
    t0 = time.time()
    stats = Counter()
    bad = Counter()
    examples = []
    done = 0
    while done < N:
        k = rng.randint(1, 4)
        n = rng.randint(2, 5)
        m = rng.randint(1, 3)
        if rng.random() < 0.5:
            n, allcols = gen_random_cells(rng, k, n=n, m=m)
        else:
            n, allcols = gen_planted(rng, k, n=n, m=m, cover=rng.random() < 0.5)
        if n ** n_blanks(allcols) > 20000:
            continue
        done += 1
        M = len(allcols)
        last = M - 1
        tw = Tower(n, allcols, k)
        pos = {j: blank_positions(allcols, j) for j in range(1, k + 1)}

        # ---- Lemma 1 ----
        above1 = [p for j in range(2, k + 1) for p in pos[j]]
        for U in all_or_sample(rng, n, above1, MAX_U):
            base = substitute(allcols, U)
            for i in range(M + 1):
                p1 = [p for p in pos[1] if p[0] < i]
                cnt = [0, 0]
                for vals in product(range(n), repeat=len(p1)):
                    cells = [list(col) for col in base]
                    for (ci, r), v in zip(p1, vals):
                        cells[ci][r] = v
                    c = end_carry(n, cells, i, last)
                    if c is not None:
                        cnt[c] += 1
                expect = tuple(min(2, x) for x in cnt)
                got = tw.run(1, U, i)
                stats["lemma1"] += 1
                if got != expect:
                    bad["lemma1"] += 1
                    if len(examples) < 5:
                        examples.append(("lemma1", show(n, allcols), U, i, got, expect))

        # ---- Lemma 2 (levels j = 2 .. k) ----
        for j in range(2, k + 1):
            above = [p for jj in range(j + 1, k + 1) for p in pos[jj]]
            for U in all_or_sample(rng, n, above, MAX_U):
                for i in range(M + 1):
                    pj = [p for p in pos[j] if p[0] < i]
                    if n ** len(pj) > 3000:
                        continue
                    cnt = Counter()
                    for vals in product(range(n), repeat=len(pj)):
                        UW = dict(U)
                        UW.update(zip(pj, vals))
                        cnt[tw.run(j - 1, UW, i)] += 1
                    expect = {q: min(2, c) for q, c in cnt.items()}
                    got = dict(tw.run(j, U, i))
                    stats["lemma2"] += 1
                    if got != expect:
                        bad["lemma2"] += 1
                        if len(examples) < 5:
                            examples.append(("lemma2", show(n, allcols), j, U, i))

        # ---- Lemma 3 (levels j = 1 .. k) ----
        for j in range(1, k + 1):
            above = [p for jj in range(j + 1, k + 1) for p in pos[jj]]
            for U in all_or_sample(rng, n, above, MAX_U):
                red = substitute(allcols, U)
                # S_j(U) = EX! v_j ... EX! v_1 : valid  ==  level-(j+1) statement with no level-(j+1) blank
                truth = bf_literal(n, red, j + 1)
                got = tw.acc(j, tw.run(j, U, M))
                stats["lemma3"] += 1
                if got != truth:
                    bad["lemma3"] += 1
                    if len(examples) < 5:
                        examples.append(("lemma3", show(n, allcols), j, U, got, truth))

        # ---- R_i = { run_{k-1}(V, i) : V a filling of the level-k blanks in columns < i } ----
        if k >= 2:
            R = {tw.init(k - 1)}
            for i in range(M + 1):
                if i > 0:
                    rows, fills = tw.local_fillings(i - 1, k)
                    R = {tw.step(k - 1, g, i - 1, tw.put(tw.u0[i - 1], rows, w)) for g in R for w in fills}
                pk = [p for p in pos[k] if p[0] < i]
                if n ** len(pk) > 3000:
                    continue
                expect = set()
                for vals in product(range(n), repeat=len(pk)):
                    expect.add(tw.run(k - 1, dict(zip(pk, vals)), i))
                stats["R_i"] += 1
                if R != expect:
                    bad["R_i"] += 1
                    if len(examples) < 5:
                        examples.append(("R_i", show(n, allcols), i))

    print("instances: %d (seed %d); statements checked: %s; violations: %s; %.0fs"
          % (done, seed, dict(stats), dict(bad) if bad else "none", time.time() - t0), flush=True)
    for e in examples:
        print("   EXAMPLE", e, flush=True)


if __name__ == "__main__":
    main()
