"""Round 3, lens "text" (second attempt): the third count of Section 6.3 in the thesis's own
model (base 2, three columns: 258,048 legal instances, 2,484 wrong yes, 12,393 wrong no), and
the paper's printed algorithm on the same family in the paper's model, with the functions of
text_counts_6_3.py (written for this review, no import from bookworm/).
usage: python3 -B text_counts_6_3_three_columns.py     (3 worker processes)
"""
import itertools, os, sys, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "text_counts_6_3.py")).read()
exec(src[:src.index("for base, m in ((2, 2), (3, 2)):")])      # definitions only

BASE, M = 2, 3
CELL = list(range(BASE)) + [B1, B2]
COLS = list(itertools.product(CELL, repeat=3))

def work(first):
    out = [0] * 8          # n_model, pr_yes, pr_no, th_yes, th_no, n_legal, tl_yes, tl_no
    for rest in itertools.product(COLS, repeat=M - 1):
        cols = [first] + list(rest)
        for top in (0, 1):
            out[0] += 1
            t = truth(BASE, cols, top, False)
            p = fun_printed(BASE, cols, top)
            th = thesis_literal(BASE, cols, top, False)
            out[1] += (p and not t); out[2] += (t and not p); out[3] += (th and not t); out[4] += (t and not th)
            if legal_thesis(BASE, cols, top):
                out[5] += 1
                t2 = truth(BASE, cols, top, True)
                th2 = thesis_literal(BASE, cols, top, True)
                out[6] += (th2 and not t2); out[7] += (t2 and not th2)
    return out

if __name__ == "__main__":
    t0 = time.time()
    with Pool(3) as pool:
        tot = [sum(x) for x in zip(*pool.map(work, COLS, chunksize=2))]
    print(f"base {BASE}, {M} columns, level 2, paper's model: {tot[0]} instances; FUN as printed: {tot[1]} wrong yes, {tot[2]} wrong no; "
          f"thesis literal: {tot[3]} wrong yes, {tot[4]} wrong no")
    print(f"base {BASE}, {M} columns, level 2, thesis's own model: {tot[5]} legal instances; thesis literal: {tot[6]} wrong yes, {tot[7]} wrong no")
    print(f"time {time.time()-t0:.0f}s")
