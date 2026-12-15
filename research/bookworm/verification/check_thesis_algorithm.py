"""The level-2 algorithm of Y. Irino's master's thesis (JAIST, March 2025, in Japanese;
http://hdl.handle.net/10119/19825), proof of Theorem 4.2, implemented by me from the
Japanese text and compared with the definition.  The thesis is an earlier, different
version of the algorithm printed in Section 6.2 of the FUN 2026 paper, so it is the most
natural 'alternative reading' of that section.

What the proof of Theorem 4.2 says (my translation):
  * columns without a level-2 blank are 'white', the others 'black';
  * white column: label each carry transition with the NUMBER of fillings of its blanks;
    then set to 0 the labels of both edges leaving a vertex if both are non-zero, and
    set to 0 every label that is 2 or more;
  * black column: label a transition 1 if digits for its level-2 blanks can be chosen so
    that its level-1 blanks are uniquely determined for these carries;
  * answer yes iff some path from carry 0 to carry 0 has label product 1.

T1  the text read literally.
T2  the most charitable variant I could construct: the rule 'both edges leaving a vertex
    are non-zero' is applied only if both edges lead to vertices from which the rest of
    the addition can still be completed (the thesis processes the columns from the most
    significant one, so this may be what is meant).  T2 is exact when there is no level-2
    blank at all.

The thesis forbids leading zeros; the FUN paper and the note do not.  The hand examples
below have written non-zero leading digits, so they are not affected.

usage: python3 check_thesis_algorithm.py
"""
from itertools import product
from ref_impl import bf_grouping, bf_literal, printed_level2, count_solutions_dp, Tower, mk, show


def labels(n, col, cin):
    """for carry-in cin: (thesis label, feasible?) for carry-out 0 and 1"""
    t2 = [r for r, x in enumerate(col) if x == -2]
    t1 = [r for r, x in enumerate(col) if x == -1]
    d = list(col)
    out = []
    for cout in (0, 1):
        counts = []
        for z in product(range(n), repeat=len(t2)):
            for r, v in zip(t2, z):
                d[r] = v
            c = 0
            for y in product(range(n), repeat=len(t1)):
                for r, v in zip(t1, y):
                    d[r] = v
                if d[0] + d[1] + cin == d[2] + n * cout:
                    c += 1
            counts.append(c)
        feasible = any(c > 0 for c in counts)
        if t2:
            lab = 1 if any(c == 1 for c in counts) else 0        # black column, Lemma 4.4
        else:
            lab = counts[0]                                       # white column: number of fillings
        out.append((lab, feasible))
    return out, bool(t2)


def thesis(n, allcols, charitable):
    m = len(allcols)
    uniq = {0: True, 1: False}          # after the last column the carry must be 0
    feas = {0: True, 1: False}
    for i in range(m - 1, -1, -1):
        nu, nf = {}, {}
        for cin in (0, 1):
            lf, black = labels(n, allcols[i], cin)
            lab = [lf[0][0], lf[1][0]]
            if not black:
                if charitable:
                    both = all(lab[k] != 0 and feas[k] for k in (0, 1))
                else:
                    both = all(lab[k] != 0 for k in (0, 1))
                new = list(lab)
                if both:
                    new = [0, 0]
                for k in (0, 1):
                    if lab[k] >= 2:
                        new[k] = 0
                lab = new
            nu[cin] = any(lab[k] == 1 and uniq[k] for k in (0, 1))
            nf[cin] = any(lf[k][1] and feas[k] for k in (0, 1))
        uniq, feas = nu, nf
    return uniq[0]


def main():
    print("(1) hand examples, base 10 ('_' level-1 blank, [..] level-2 blank):")
    ex = [
        ("10_ + 10_ = 2_0     (the note's example)", mk(10, [(-1, -1, 0), (0, 0, -1), (1, 1, 2)], 0)),
        ("10[A] + 10_ = 2__", mk(10, [(-2, -1, -1), (0, 0, -1), (1, 1, 2)], 0)),
        ("10_ + 10_ = 200", mk(10, [(-1, -1, 0), (0, 0, 0), (1, 1, 2)], 0)),
        ("1[A]0_ + 100_ = 2500", mk(10, [(-1, -1, 0), (0, 0, 0), (-2, 0, 5), (1, 1, 2)], 0)),
        ("10_ + 10_ = [2]_0", mk(10, [(-1, -1, 0), (0, 0, -1), (1, 1, -2)], 0)),
    ]
    for label, (n, cols) in ex:
        truth = bf_literal(n, cols, 2)
        assert truth == bf_grouping(n, cols, 2) == Tower(n, cols, 2).decide()
        print("    %-42s definition: %-5s | FUN Section 6.2 as printed: %-5s | thesis literal (T1): %-5s | "
              "thesis charitable (T2): %-5s" % (label, truth, printed_level2(n, cols),
                                                thesis(n, cols, False), thesis(n, cols, True)))

    print("(2) every level-2 instance with top a written 0/1:")
    for n, m in ((2, 1), (2, 2), (3, 1), (3, 2), (2, 3)):
        opts = list(range(n)) + [-1, -2]
        tot = 0
        st = {"FUN": [0, 0], "T1": [0, 0], "T2": [0, 0]}
        white_only_T2_bad = 0
        first = {}
        for cells in product(opts, repeat=3 * m):
            cols = [tuple(cells[3 * i:3 * i + 3]) for i in range(m)]
            has2 = -2 in cells
            for alpha in (0, 1):
                allcols = cols + [(0, 0, alpha)]
                tot += 1
                truth = bf_grouping(n, allcols, 2)
                for name, ans in (("FUN", printed_level2(n, allcols)), ("T1", thesis(n, allcols, False)),
                                  ("T2", thesis(n, allcols, True))):
                    if ans != truth:
                        st[name][0 if ans else 1] += 1
                        first.setdefault((name, "wrong yes" if ans else "wrong no"), show(n, allcols))
                        if name == "T2" and not has2:
                            white_only_T2_bad += 1
        print("    base %d, %d column(s): %d instances; FUN printed: %d wrong yes, %d wrong no; thesis literal T1: "
              "%d wrong yes, %d wrong no; thesis charitable T2: %d wrong yes, %d wrong no "
              "(T2 errors on instances without a level-2 blank: %d)"
              % (n, m, tot, st["FUN"][0], st["FUN"][1], st["T1"][0], st["T1"][1], st["T2"][0], st["T2"][1],
                 white_only_T2_bad), flush=True)
        if (n, m) == (2, 2):
            for key in sorted(first):
                print("        first %s of %s: %s" % (key[1], key[0], first[key]))


if __name__ == "__main__":
    main()
