"""Is there a reading of the paper's Section 6.2 under which the printed level-2 algorithm
is correct?  Five readings are compared with the definition on EVERY level-2 instance of
small families that lie inside the paper's model (top cell alpha a written 0 or 1).

R1  literal (the note's reading): edge v_{i-1,b} -> v_{i,b'} iff some assignment of the
    column's type-2 entries leaves exactly one filling of its type-1 entries consistent
    with (b, b'); answer yes iff a path v_{0,0} -> v_{m+1,0} exists.
R2  as R1 but with the start/end sets printed in Section 6.1
    ("from v_{0,0} and v_{0,1} to v_{m+1,0} or v_{m+1,1}").
R3  as R1 but "valid path" read as "the path is the only path" in that graph.
R4  as R1, and in addition the graph of FEASIBLE transitions (Lemma 16, type-2 entries
    treated as free) has exactly one path v_{0,0} -> v_{m+1,0}.
R5  edge read as: some type-2 assignment leaves exactly one type-1 filling consistent
    with carry-in b (over both carry-outs), and that filling has carry-out b'.

usage: python3 run_printed_readings.py <family> ...     family = base:columns
"""
import sys
from itertools import product
from ref_impl import bf_grouping, printed_edge1, printed_edge2, show


def edge5(n, col, b, b2):
    t2 = [r for r, x in enumerate(col) if x == -2]
    t1 = [r for r, x in enumerate(col) if x == -1]
    d = list(col)
    for z in product(range(n), repeat=len(t2)):
        for r, v in zip(t2, z):
            d[r] = v
        outs = []
        for y in product(range(n), repeat=len(t1)):
            for r, v in zip(t1, y):
                d[r] = v
            tot = d[0] + d[1] + b - d[2]
            if tot == 0:
                outs.append(0)
            elif tot == n:
                outs.append(1)
        if len(outs) == 1 and outs[0] == b2:
            return True
    return False


def npaths(n, allcols, edge, start=(0,), end=(0,)):
    ways = {b: 1 for b in start}
    for col in allcols:
        new = {}
        for b, w in ways.items():
            for b2 in (0, 1):
                if edge(n, col, b, b2):
                    new[b2] = new.get(b2, 0) + w
        ways = new
    return sum(w for b, w in ways.items() if b in end)


def readings(n, allcols):
    p_unique = npaths(n, allcols, printed_edge2)
    p_feasible = npaths(n, allcols, printed_edge1)
    return {
        "R1": p_unique >= 1,
        "R2": npaths(n, allcols, printed_edge2, start=(0, 1), end=(0, 1)) >= 1,
        "R3": p_unique == 1,
        "R4": p_unique >= 1 and p_feasible == 1,
        "R5": npaths(n, allcols, edge5) >= 1,
    }


def main():
    for fam in sys.argv[1:]:
        n, m = [int(x) for x in fam.split(":")]
        opts = list(range(n)) + [-1, -2]
        tot = 0
        wy = {}
        wn = {}
        ex = {}
        for cells in product(opts, repeat=3 * m):
            cols = [tuple(cells[3 * i:3 * i + 3]) for i in range(m)]
            for alpha in (0, 1):
                allcols = cols + [(0, 0, alpha)]
                tot += 1
                truth = bf_grouping(n, allcols, 2)
                for name, ans in readings(n, allcols).items():
                    if ans and not truth:
                        wy[name] = wy.get(name, 0) + 1
                        ex.setdefault((name, "wrong yes"), show(n, allcols))
                    if truth and not ans:
                        wn[name] = wn.get(name, 0) + 1
                        ex.setdefault((name, "wrong no"), show(n, allcols))
        print("base %d, %d column(s), level 2, top a written 0/1: %d instances" % (n, m, tot))
        for name in ("R1", "R2", "R3", "R4", "R5"):
            print("   %s: wrong yes %d, wrong no %d" % (name, wy.get(name, 0), wn.get(name, 0)))
        for key in sorted(ex):
            print("      first %s of %s: %s" % (key[1], key[0], ex[key]))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
