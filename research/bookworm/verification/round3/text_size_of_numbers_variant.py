"""Round 3, lens "text": the construction in the proof of Lemma 6 exactly as written there
(pieces NOT merged, a level without blanks keeps the pieces of the level below): largest
number of pieces, largest |end point| and largest |number formed|, relative to n.
usage: python3 -B text_size_of_numbers_variant.py
"""
import itertools, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "text_size_of_numbers.py")).read()
start = src.index("# ------------------------------------------------------------------ Part B")
exec(src[start:src.index("ROOT = os.path.dirname")])
SIGN = (1, 1, -1)
for n in list(range(2, 13)) + [100, 10 ** 18, 2 ** 1100 + 1]:
    worst_end = worst_formed = worst_pieces = 0
    for pattern in itertools.product(range(7), repeat=3):
        p = chi_pieces(n)
        for j in range(1, 7):
            rows = [r for r in range(3) if pattern[r] == j]
            if not rows and j >= 2:
                # "beta_j(x) is 1 on beta_{j-1}(x) and 0 elsewhere": same pieces
                p = [(lo, hi, frozenset({(v, 1)})) for lo, hi, v in p]
                continue
            A = sum(1 for r in rows if SIGN[r] > 0); S = len(rows) - A
            formed = []
            p = lift_text(p, -(n - 1) * S, (n - 1) * A, len(rows), j, False, formed)
            worst_formed = max([worst_formed] + [abs(v) for v in formed])
            worst_end = max([worst_end] + [abs(v) for lo, hi, _ in p for v in (lo, hi) if v is not None])
            worst_pieces = max(worst_pieces, len(p))
    name = str(n) if n < 10 ** 7 else f"~2^{n.bit_length() - 1}"
    print(f"base {name}: most pieces {worst_pieces}; largest |end point| = 2n{worst_end - 2*n:+d}; largest |number formed| = 2n{worst_formed - 2*n:+d}; within 4n: {worst_formed <= 4*n}")
