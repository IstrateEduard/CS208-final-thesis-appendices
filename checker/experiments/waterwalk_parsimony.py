"""Experiment: is the Water Walk reduction parsimonious for arm length L?

For every source graph G on small grids (every spanning subgraph of the grid in which all
degrees are 2 or 3) we count
    * the Hamiltonian cycles of G, and
    * the solutions of the Water Walk instance built from G with tiles of arm length L.
A parsimonious reduction needs the two counts to be equal for every G.

To keep the run short, counting stops as soon as an instance shows more solutions than
Hamiltonian cycles (the column "solutions" then reads as a lower bound, marked with >=).

Run from the project folder:
    python3 -m checker.experiments.waterwalk_parsimony                 (default grids, L = 1..4)
    python3 -m checker.experiments.waterwalk_parsimony 3,4 3x4 2x6     (L = 3 and 4 on chosen grids)
"""

import sys
import time

from ..hamilton import count_hamiltonian_cycles
from ..metacell import all_source_graphs
from ..waterwalk import count_solutions_fast
from ..waterwalk_gadget import build_instance, tile_size


def run(grids, arm_lengths, out=sys.stdout):
    def say(text=''):
        print(text, file=out)
        out.flush()

    say(f'{"grid":>5} {"L":>2} {"board":>7} {"graphs":>7} {"with HC":>8} {"HC total":>9} {"solutions":>11} '
        f'{"equal":>6} {"unequal":>8}  first unequal (HC, solutions)')
    verdict = {L: True for L in arm_lengths}
    for rows, cols in grids:
        graphs = list(all_source_graphs(rows, cols))
        verts = [(i, j) for i in range(rows) for j in range(cols)]
        hc = [count_hamiltonian_cycles(verts, g) for g in graphs]
        for L in arm_lengths:
            t0 = time.time()
            equal = unequal = total = 0
            example = '-'
            for g, h in zip(graphs, hc):
                puzzle, _ = build_instance(rows, cols, g, L)
                s = count_solutions_fast(puzzle, stop_after=h + 1)
                total += s
                if s == h:
                    equal += 1
                else:
                    unequal += 1
                    verdict[L] = False
                    if example == '-':
                        example = f'({h}, >={s})'
            k = tile_size(L)
            shown = f'{total}' if unequal == 0 else f'>={total}'
            say(f'{rows}x{cols:<3} {L:>2} {rows * k:>3}x{cols * k:<3} {len(graphs):>7} {sum(1 for h in hc if h):>8} '
                f'{sum(hc):>9} {shown:>11} {equal:>6} {unequal:>8}  {example}   [{time.time() - t0:.1f}s]')
    say()
    for L, ok in verdict.items():
        say(f'arm length {L}: ' + ('solutions = Hamiltonian cycles on every graph tested'
                                   if ok else 'NOT parsimonious (some graph has more solutions than Hamiltonian cycles)'))
    return verdict


if __name__ == '__main__':
    args = sys.argv[1:]
    lengths = [1, 2, 3, 4]
    if args and 'x' not in args[0]:
        lengths = [int(x) for x in args[0].split(',')]
        args = args[1:]
    grids = [tuple(int(x) for x in a.split('x')) for a in args] or [(2, 2), (2, 3), (3, 3), (2, 4), (2, 5), (3, 4)]
    run(grids, lengths)
