"""Round-2 referee, task 4: how many pieces can beta_j have?  (own implementation)
merged   = number of maximal intervals on which beta_j is constant (the true minimum number of pieces)
unmerged = number of intervals produced by the construction in the proof of Lemma 6 without merging
"""
import sys, os
from itertools import product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import section5_impl as S

def probe(bases, verbose=False):
    best = {}
    for n in bases:
        mx_m = mx_u = 0; arg_m = arg_u = None
        for pat in product(range(0, 4), repeat=3):
            col = tuple(-l if l else 0 for l in pat)
            for j in range(0, 4):
                a = len(S.column_pieces(n, col, j, merge=True))
                b = len(S.column_pieces(n, col, j, merge=False))
                if a > mx_m: mx_m, arg_m = a, (col, j)
                if b > mx_u: mx_u, arg_u = b, (col, j)
        best[n] = (mx_m, arg_m, mx_u, arg_u)
        print("base %s: max merged pieces %d at col,level %s ; max unmerged %d at %s" % (n, mx_m, arg_m, mx_u, arg_u), flush=True)
    return best

if __name__ == "__main__":
    probe(list(range(2, 41)) + [64, 100, 101, 1000, 10**6, 10**12 + 39, 10**18, 2**60 - 93, 10**30])
