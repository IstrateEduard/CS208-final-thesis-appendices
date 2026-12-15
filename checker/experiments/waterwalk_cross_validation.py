"""Cross-validation of the Water Walk checker against an independently written one.

research/rules/waterwalk_fixture_check.py was written separately, straight from the puzz.link
engine source, by a different author who did not see this project's checker. It contains its
own rule validator (`spec_valid`) and its own solver (`solve`). This script compares

  A. the two validators, on every simple closed loop of small random boards;
  B. the two solvers, on the smaller boards produced by the reduction (the other solver is
     a plain search and becomes slow on large boards);
  C. the two validators, on every loop that this project's solver examines while solving
     the reduction boards with arm length 3 (accepted and rejected loops alike).

Run from the project folder:   python3 -m checker.experiments.waterwalk_cross_validation
"""

import importlib.util
import os
import random
import sys
import time

from ..grid import edge
from ..hamilton import count_hamiltonian_cycles
from ..metacell import all_source_graphs
from ..waterwalk import WaterWalk, count_solutions_fast, is_solution
from ..waterwalk_gadget import build_instance

HERE = os.path.dirname(os.path.abspath(__file__))
OTHER = os.path.join(HERE, '..', '..', 'research', 'rules', 'waterwalk_fixture_check.py')


def load_other():
    spec = importlib.util.spec_from_file_location('independent_waterwalk', OTHER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def to_other_board(other, puzzle, edges=()):
    board = other.Board(puzzle.rows, puzzle.cols)
    for (r, c) in puzzle.water:
        board.water[r][c] = True
    for (r, c), n in puzzle.clues.items():
        board.qnum[r][c] = n
    board.edges = {frozenset(e) for e in edges}
    return board


def part_a(other, boards=400, seed=1):
    rng = random.Random(seed)
    cycles_cache = {}
    checked = accepted = disagreements = 0
    for _ in range(boards):
        rows, cols = rng.randint(2, 4), rng.randint(2, 4)
        cells = [(r, c) for r in range(rows) for c in range(cols)]
        water = frozenset(x for x in cells if rng.random() < rng.choice([0.0, 0.25, 0.5]))
        ground = [x for x in cells if x not in water]
        clues = {x: rng.randint(1, 7) for x in rng.sample(ground, min(len(ground), rng.randint(0, 3)))}
        puzzle = WaterWalk(rows, cols, water, clues)
        if (rows, cols) not in cycles_cache:
            cycles_cache[(rows, cols)] = [frozenset(edge(*tuple(e)) for e in cyc)
                                          for cyc in other.all_simple_cycles(rows, cols)]
        for loop in cycles_cache[(rows, cols)]:
            mine = is_solution(puzzle, loop)
            theirs = other.spec_valid(to_other_board(other, puzzle, loop))
            checked += 1
            accepted += mine
            if mine != theirs:
                disagreements += 1
                print('DISAGREE', rows, cols, sorted(water), clues, sorted(loop), mine, theirs)
    print(f'A. validators: {checked} (board, loop) pairs on {boards} random boards up to 4x4; '
          f'{accepted} accepted by this project\'s validator; disagreements: {disagreements}')
    return disagreements == 0


def part_b(other, cases=(((2, 2), 1), ((2, 2), 2), ((2, 3), 1), ((3, 3), 1)), cap=5000):
    ok = True
    print('B. solvers on reduction boards (counts are capped at %d):' % cap)
    print(f'   {"grid":>5} {"L":>2} {"graphs":>7} {"agree":>6} {"differ":>7} {"not finished":>13}   seconds')
    for (rows, cols), L in cases:
        graphs = list(all_source_graphs(rows, cols))
        if True:
            t0 = time.time()
            agree = differ = unfinished = 0
            for g in graphs:
                puzzle, _ = build_instance(rows, cols, g, L)
                mine = count_solutions_fast(puzzle, stop_after=cap)
                found, exhausted, _nodes = other.solve(to_other_board(other, puzzle), limit=cap, node_limit=2_000_000)
                if not exhausted and len(found) < cap:
                    unfinished += 1
                elif len(found) == mine:
                    agree += 1
                else:
                    differ += 1
                    ok = False
                    print('   DIFFER', rows, cols, L, sorted(tuple(sorted(e)) for e in g), mine, len(found))
            print(f'   {rows}x{cols:<3} {L:>2} {len(graphs):>7} {agree:>6} {differ:>7} {unfinished:>13}   {time.time() - t0:.1f}')
            sys.stdout.flush()
    return ok


def part_c(other, grids=((2, 2), (2, 3), (3, 3), (2, 4), (2, 5), (3, 4)), L=3):
    from ..loopsat import enumerate_loops
    from ..waterwalk import necessary_clauses, wrong_stretches
    examined = accepted = disagreements = 0
    for rows, cols in grids:
        for g in all_source_graphs(rows, cols):
            puzzle, _ = build_instance(rows, cols, g, L)

            def both(loop, puzzle=puzzle):
                nonlocal examined, accepted, disagreements
                mine = is_solution(puzzle, loop)
                theirs = other.spec_valid(to_other_board(other, puzzle, loop))
                examined += 1
                accepted += mine
                if mine != theirs:
                    disagreements += 1
                    print('   DISAGREE on a loop of the', rows, 'x', cols, 'tiling')
                return mine

            for _ in enumerate_loops(puzzle.rows, puzzle.cols, is_solution=both,
                                     extra_clauses=necessary_clauses(puzzle),
                                     must_visit=puzzle.clues.keys(), explain=wrong_stretches(puzzle)):
                pass
    print(f'C. validators on the arm-length-{L} reduction boards: {examined} loops examined, '
          f'{accepted} accepted by both, disagreements: {disagreements}')
    return disagreements == 0


def part_d(other):
    """This project's validator on the puzz.link engine's own test boards.

    The boards are decoded with the independent module's reader of the engine's file format.
    The engine expects exactly one of them to be accepted (failure code None)."""
    fixtures = other.load_fixtures(None)[0]
    agree = 0
    for expected, text in fixtures:
        board = other.decode_pzprv3(text)
        water = frozenset((r, c) for r in range(board.rows) for c in range(board.cols) if board.water[r][c])
        clues = {(r, c): board.qnum[r][c] for r in range(board.rows) for c in range(board.cols)
                 if board.qnum[r][c] > 0}
        puzzle = WaterWalk(board.rows, board.cols, water, clues)
        loop = frozenset(edge(*tuple(e)) for e in board.edges)
        mine_accepts = is_solution(puzzle, loop)
        ok = mine_accepts == (expected is None)
        agree += ok
        if not ok:
            print('   DISAGREE with the engine on fixture expecting', expected)
    print(f'D. this project\'s validator on the engine\'s own test boards: {agree} of {len(fixtures)} verdicts '
          f'match the engine (1 board accepted, {len(fixtures) - 1} rejected)')
    return agree == len(fixtures)


if __name__ == '__main__':
    other = load_other()
    only = sys.argv[1] if len(sys.argv) > 1 else 'ABCD'
    results = []
    if 'A' in only:
        results.append(part_a(other))
    if 'B' in only:
        results.append(part_b(other))
    if 'C' in only:
        results.append(part_c(other))
    if 'D' in only:
        results.append(part_d(other))
    print()
    print('RESULT:', 'agreement everywhere tested' if all(results) else 'DISAGREEMENT FOUND - investigate')
