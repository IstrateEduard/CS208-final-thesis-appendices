"""Round 3, lens "text": the worked examples of Sections 6.1 and 6.2 of the note (v0.3),
checked with code written for this review (no import from bookworm/ in the first part),
then compared with bookworm.restoration.

usage: python3 -B research/bookworm/verification/round3/text_examples.py
"""
import itertools, os, sys

BL1, BL2 = "_", "A"


def parse(base, a, b, s):
    """Strings, most significant digit first.  Returns (base, columns least significant first, top)."""
    m = len(a)
    assert len(b) == m and len(s) in (m, m + 1)
    top = "0" if len(s) == m else s[0]
    s = s[-m:]
    conv = lambda ch: ch if ch in (BL1, BL2) else int(ch)
    cols = [(conv(a[m - 1 - i]), conv(b[m - 1 - i]), conv(s[m - 1 - i])) for i in range(m)]
    return base, cols, conv(top)


def cells(inst):
    base, cols, top = inst
    out = []
    for i, col in enumerate(cols):
        for r, c in enumerate(col):
            out.append(((i, r), c))
    out.append((("top", 2), top))
    return out


def value(inst, filling):
    """The three numbers A, B, S (S including the top cell) after filling; all blanks must be filled."""
    base, cols, top = inst
    get = lambda pos, c: filling[pos] if c in (BL1, BL2) else c
    A = sum(get((i, 0), col[0]) * base ** i for i, col in enumerate(cols))
    B = sum(get((i, 1), col[1]) * base ** i for i, col in enumerate(cols))
    S = sum(get((i, 2), col[2]) * base ** i for i, col in enumerate(cols)) + get(("top", 2), top) * base ** len(cols)
    return A, B, S


def solutions(inst, fixed):
    """All fillings of the level-1 blanks that make A + B = S, with the level-2 blanks set by `fixed`."""
    base = inst[0]
    pos1 = [p for p, c in cells(inst) if c == BL1]
    out = []
    for ds in itertools.product(range(base), repeat=len(pos1)):
        f = dict(fixed)
        f.update(zip(pos1, ds))
        A, B, S = value(inst, f)
        if A + B == S:
            out.append(value(inst, f))
    return out


def level2_truth(inst):
    base = inst[0]
    pos2 = [p for p, c in cells(inst) if c == BL2]
    per = {}
    for ds in itertools.product(range(base), repeat=len(pos2)):
        per[ds] = len(solutions(inst, dict(zip(pos2, ds))))
    return any(v == 1 for v in per.values()), per


# ---- the algorithm printed in FUN 2026, Section 6.2, read as "a path from carry 0 to carry 0" ----
def col_fillings(base, col, cin, cout, lvl2_digits):
    """Number of fillings of the level-1 blanks of the column consistent with (cin, cout)."""
    rows1 = [r for r, c in enumerate(col) if c == BL1]
    rows2 = [r for r, c in enumerate(col) if c == BL2]
    cnt = 0
    for ds in itertools.product(range(base), repeat=len(rows1)):
        v = list(col)
        for r, d in zip(rows2, lvl2_digits):
            v[r] = d
        for r, d in zip(rows1, ds):
            v[r] = d
        if v[0] + v[1] + cin == v[2] + base * cout:
            cnt += 1
    return cnt


def unique_edge(base, col, cin, cout):
    """Edge rule of FUN 6.2: some assignment of the type-2 entries leaves exactly one filling of the type-1 entries."""
    rows2 = [r for r, c in enumerate(col) if c == BL2]
    return any(col_fillings(base, col, cin, cout, ds) == 1 for ds in itertools.product(range(base), repeat=len(rows2)))


def all_cols(inst):
    base, cols, top = inst
    return cols + [(0, 0, top)]


def fun_printed(inst, trace=False):
    base = inst[0]
    reach = {0}
    for i, col in enumerate(all_cols(inst)):
        edges = [(b, b2) for b in (0, 1) for b2 in (0, 1) if unique_edge(base, col, b, b2)]
        if trace:
            print(f"      column {i + 1} {col}: FUN edges (carry in, carry out) {edges}")
        reach = {b2 for b, b2 in edges if b in reach}
    return 0 in reach


# ---- the algorithm of the thesis, proof of Theorem 4.2, literal reading, without the leading-zero rule ----
def thesis_literal(inst, trace=False):
    base = inst[0]
    layers = []
    for i, col in enumerate(all_cols(inst)):
        black = BL2 in col
        lab = {}
        for cin in (0, 1):
            for cout in (0, 1):
                if black:
                    lab[(cin, cout)] = 1 if unique_edge(base, col, cin, cout) else 0
                else:
                    lab[(cin, cout)] = col_fillings(base, col, cin, cout, ())
        before = dict(lab)
        if not black:
            for cin in (0, 1):
                if lab[(cin, 0)] != 0 and lab[(cin, 1)] != 0:        # rule (a): both edges leaving v_{i,cin} non-zero
                    lab[(cin, 0)] = lab[(cin, 1)] = 0
            for key in lab:                                           # rule (b): label 2 or more
                if lab[key] >= 2:
                    lab[key] = 0
        if trace:
            print(f"      column {i + 1} {col} ({'black' if black else 'white'}): labels {before} -> after pruning {lab}")
        layers.append(lab)
    reach = {0}
    for lab in layers:
        reach = {cout for (cin, cout), v in lab.items() if v == 1 and cin in reach}
    return 0 in reach


EXAMPLES = [
    (10, "10_", "10_", "2_0", "6.1 first example"),
    (10, "10A", "10_", "2__", "6.1 / 6.2 wrong yes"),
    (2, "11", "1_", "1__", "6.1 base-2 example"),
    (10, "1A_", "10_", "250", "6.2 wrong no"),
    (10, "10_", "10_", "200", "6.2 simpler wrong no (literal reading)"),
    (2, "01", "0_", "__", "round-1 referee's example (not in the text of v0.3)"),
]

if __name__ == "__main__":
    for base, a, b, s, where in EXAMPLES:
        inst = parse(base, a, b, s)
        truth, per = level2_truth(inst)
        print(f"base {base}: {a} + {b} = {s}   [{where}]")
        if len(per) == 1:
            sols = solutions(inst, {})
            print(f"    level-1 solutions: {len(sols)}" + (f"  {sols}" if len(sols) <= 3 else ""))
        else:
            print(f"    solutions per value of A: {[per[k] for k in sorted(per)]}")
            good = [k[0] for k in sorted(per) if per[k] == 1]
            print(f"    values of A leaving exactly one solution: {good}")
            for g in good:
                pos2 = [p for p, c in cells(inst) if c == BL2]
                print(f"    A = {g}: the solution is {solutions(inst, {pos2[0]: g})}")
        print(f"    definition (level 2): {truth}")
        print(f"    FUN 6.2 as printed (own code): {fun_printed(inst, trace=True)}")
        print(f"    thesis, literal (own code): {thesis_literal(inst, trace=True)}")

    # comparison with the project's code
    ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
    sys.path.insert(0, ROOT)
    from bookworm import restoration as R
    bad = 0
    for base, a, b, s, where in EXAMPLES:
        inst = parse(base, a, b, s)
        p = R.parse(base, a, b, s)
        mine = (level2_truth(inst)[0], fun_printed(inst), thesis_literal(inst))
        theirs = (R.brute_force(p, 2), R.printed_level2(p), R.thesis_level2(p))
        bad += mine != theirs
        print(f"project code on {a} + {b} = {s} (base {base}): definition, printed, thesis = {theirs}; mine = {mine}")
    print("disagreements with the project's code on the examples:", bad)
