"""Round 3, lens "text": the counts of Section 6.3 for the smallest family (base 2, two
columns; and base 3, two columns in the thesis's model), recomputed with code written for
this review.  No import from bookworm/.

Paper's model: top cell a written 0 or 1, every digit allowed.
Thesis's model (as described in the round-2 report): in addition, in the leading column the two
addend cells are never 0 (written or filled), and the sum cell is never 0 when the sum has m digits.

usage: python3 -B text_counts_6_3.py
"""
import itertools

B1, B2 = "_", "A"


def allowed(base, m, top, ci, r, lz):
    if lz and ci == m - 1 and (r in (0, 1) or (r == 2 and top == 0)):
        return range(1, base)
    return range(base)


def legal_thesis(base, cols, top):
    a, b, s = cols[-1]
    return not (a == 0 or b == 0 or (s == 0 and top == 0))


def col_count(base, m, top, ci, col, cin, cout, z, lz):
    """number of fillings of the level-1 blanks of column ci (level-2 blanks set to z) consistent with (cin, cout)"""
    r1 = [r for r, c in enumerate(col) if c == B1]
    r2 = [r for r, c in enumerate(col) if c == B2]
    cnt = 0
    for y in itertools.product(*[allowed(base, m, top, ci, r, lz) for r in r1]):
        v = list(col)
        for r, d in zip(r2, z): v[r] = d
        for r, d in zip(r1, y): v[r] = d
        cnt += (v[0] + v[1] + cin == v[2] + base * cout)
    return cnt


def z_options(base, m, top, ci, col, lz):
    r2 = [r for r, c in enumerate(col) if c == B2]
    return itertools.product(*[allowed(base, m, top, ci, r, lz) for r in r2])


def truth(base, cols, top, lz):
    """some digits for the level-2 blanks leave exactly one solution (count by carries, exact)"""
    m = len(cols)
    full = cols + [(0, 0, top)]
    per_col = []
    for ci, col in enumerate(full):
        opts = []
        for z in z_options(base, m, top, ci, col, lz):
            opts.append({(cin, cout): col_count(base, m, top, ci, col, cin, cout, z, lz) for cin in (0, 1) for cout in (0, 1)})
        per_col.append(opts)
    for choice in itertools.product(*per_col):
        vec = {0: 1, 1: 0}
        for M in choice:
            vec = {cout: sum(vec[cin] * M[(cin, cout)] for cin in (0, 1)) for cout in (0, 1)}
        if vec[0] == 1:
            return True
    return False


def labels(base, cols, top, lz):
    m = len(cols)
    out = []
    for ci, col in enumerate(cols + [(0, 0, top)]):
        black = B2 in col
        lab = {}
        for cin in (0, 1):
            for cout in (0, 1):
                if black:
                    lab[(cin, cout)] = int(any(col_count(base, m, top, ci, col, cin, cout, z, lz) == 1
                                               for z in z_options(base, m, top, ci, col, lz)))
                else:
                    lab[(cin, cout)] = col_count(base, m, top, ci, col, cin, cout, (), lz)
        out.append((black, lab))
    return out


def fun_printed(base, cols, top, lz=False):
    m = len(cols)
    reach = {0}
    for ci, col in enumerate(cols + [(0, 0, top)]):
        reach = {cout for cin in reach for cout in (0, 1)
                 if any(col_count(base, m, top, ci, col, cin, cout, z, lz) == 1 for z in z_options(base, m, top, ci, col, lz))}
    return 0 in reach


def thesis_literal(base, cols, top, lz):
    reach = {0}
    for black, lab in labels(base, cols, top, lz):
        lab = dict(lab)
        if not black:
            for cin in (0, 1):
                if lab[(cin, 0)] and lab[(cin, 1)]:
                    lab[(cin, 0)] = lab[(cin, 1)] = 0
            for key in lab:
                if lab[key] >= 2:
                    lab[key] = 0
        reach = {cout for (cin, cout), v in lab.items() if v == 1 and cin in reach}
    return 0 in reach


def family(base, m):
    cell = list(range(base)) + [B1, B2]
    for cols in itertools.product(itertools.product(cell, repeat=3), repeat=m):
        for top in (0, 1):
            yield list(cols), top


for base, m in ((2, 2), (3, 2)):
    n_model = pr_yes = pr_no = th_yes = th_no = 0
    n_legal = tl_yes = tl_no = 0
    for cols, top in family(base, m):
        n_model += 1
        t = truth(base, cols, top, False)
        p = fun_printed(base, cols, top)
        th = thesis_literal(base, cols, top, False)
        pr_yes += (p and not t); pr_no += (t and not p)
        th_yes += (th and not t); th_no += (t and not th)
        if legal_thesis(base, cols, top):
            n_legal += 1
            t2 = truth(base, cols, top, True)
            th2 = thesis_literal(base, cols, top, True)
            tl_yes += (th2 and not t2); tl_no += (t2 and not th2)
    print(f"base {base}, {m} columns, level 2, paper's model: {n_model} instances; FUN as printed: {pr_yes} wrong yes, {pr_no} wrong no; "
          f"thesis literal: {th_yes} wrong yes, {th_no} wrong no", flush=True)
    print(f"base {base}, {m} columns, level 2, thesis's own model: {n_legal} legal instances; thesis literal: {tl_yes} wrong yes, {tl_no} wrong no", flush=True)
