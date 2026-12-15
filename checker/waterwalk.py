"""Water Walk: rules, a validator and an exhaustive solver.

Rules (puzz.link id "waterwalk"; see research/rules/waterwalk.md for the sourcing):
  1. Draw one closed loop through the centres of orthogonally adjacent cells.
     It may not branch or cross itself. It need not visit every cell.
  2. Every numbered cell is on the loop.
  3. The loop never passes through more than 2 water cells in a row.
  4. A number says how many cells are in the unbroken stretch of ground cells of the loop
     that the numbered cell lies on (the numbered cell itself included).
"""

import sys
from dataclasses import dataclass, field

from .grid import cyclic_runs, edge, edges_of_walk, loop_cells

sys.setrecursionlimit(100000)


@dataclass
class WaterWalk:
    rows: int
    cols: int
    water: frozenset                              # the water cells; every other cell is ground
    clues: dict = field(default_factory=dict)     # ground cell -> number

    def is_water(self, cell):
        return cell in self.water

    def render(self, edges=()):
        """A small text picture: '~' water, '.' ground, digits/letters for clues, '*' loop."""
        on_loop = {cell for e in edges for cell in e}
        lines = []
        for r in range(self.rows):
            row = []
            for c in range(self.cols):
                cell = (r, c)
                if cell in self.clues:
                    n = self.clues[cell]
                    ch = str(n) if n < 10 else chr(ord('A') + n - 10)
                elif cell in self.water:
                    ch = '~'
                else:
                    ch = '.'
                row.append(ch + ('*' if cell in on_loop else ' '))
            lines.append(''.join(row).rstrip())
        return '\n'.join(lines)


def violations(puzzle, edges):
    """List the rules that the drawing `edges` breaks. An empty list means: valid solution."""
    order = loop_cells(edges)
    if order is None:
        return ['not exactly one closed loop']
    problems = []
    on_loop = set(order)
    for run in cyclic_runs(order, puzzle.is_water):
        if len(run) > 2:
            problems.append(f'{len(run)} water cells in a row at {run[0]}')
    for run in cyclic_runs(order, lambda cell: not puzzle.is_water(cell)):
        for cell in run:
            number = puzzle.clues.get(cell)
            if number is not None and number != len(run):
                problems.append(f'clue {number} at {cell} sits on a ground stretch of {len(run)}')
    for cell in puzzle.clues:
        if cell not in on_loop:
            problems.append(f'numbered cell {cell} is not on the loop')
    return problems


def is_solution(puzzle, edges):
    return not violations(puzzle, edges)


def solutions(puzzle):
    """Yield every solution of `puzzle` exactly once, as a frozenset of edges.

    How each loop is found exactly once: every loop has a smallest cell s (first in reading
    order). The loop must leave s to the right and return to s from below, because the cells
    above and to the left of s are smaller than s. So for each candidate s we grow a path
    s -> right -> ... -> below -> s that never uses a cell smaller than s.
    """
    first_clue = min(puzzle.clues) if puzzle.clues else None
    for r in range(puzzle.rows - 1):
        for c in range(puzzle.cols - 1):
            s = (r, c)
            if first_clue is not None and s > first_clue:
                return  # the loop must contain first_clue, so its smallest cell is <= first_clue
            yield from _grow(puzzle, s)


def _grow(puzzle, s):
    rows, cols = puzzle.rows, puzzle.cols
    is_water, clues = puzzle.is_water, puzzle.clues
    right, below = (s[0], s[1] + 1), (s[0] + 1, s[1])
    path = [s, right]
    used = {s, right}

    def tail_is_fine():
        """Cheap test on the stretch of same-terrain cells at the end of the path.

        It only rejects paths that can never become solutions, so it never loses a solution:
        stretches only grow as the path grows (the stretch touching s may also grow backwards
        when the loop closes, which again only makes it longer).
        """
        last_is_water = is_water(path[-1])
        i = len(path) - 1
        while i >= 0 and is_water(path[i]) == last_is_water:
            i -= 1
        stretch = path[i + 1:]
        if last_is_water:
            if len(stretch) > 2:
                return False
        else:
            for cell in stretch:
                number = clues.get(cell)
                if number is not None and len(stretch) > number:
                    return False
        # A ground stretch that has just ended, and that does not reach back to s, is final.
        if i >= 0 and last_is_water and len(stretch) == 1:
            j = i
            while j >= 0 and not is_water(path[j]):
                j -= 1
            if j >= 0:  # bounded by water on both sides, so its length will not change
                finished = path[j + 1:i + 1]
                for cell in finished:
                    number = clues.get(cell)
                    if number is not None and number != len(finished):
                        return False
        return True

    def step():
        cur = path[-1]
        if cur == below:
            candidate = edges_of_walk(path)
            if is_solution(puzzle, candidate):
                yield candidate
            return
        r, c = cur
        for nxt in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)):
            if not (0 <= nxt[0] < rows and 0 <= nxt[1] < cols):
                continue
            if nxt in used or nxt < s:
                continue
            path.append(nxt)
            used.add(nxt)
            if tail_is_fine():
                yield from step()
            used.discard(nxt)
            path.pop()

    if below == right:  # cannot happen on a grid; kept for clarity
        return
    if tail_is_fine():
        yield from step()


def count_solutions(puzzle):
    return sum(1 for _ in solutions(puzzle))


# ---------------------------------------------------------------------------------------
# Fast solver (SAT based). Same answers as `solutions`, much faster on large boards.
# ---------------------------------------------------------------------------------------

MAX_STRETCH_CANDIDATES = 4000


def stretch_candidates(puzzle, clue_cell, number, limit=MAX_STRETCH_CANDIDATES):
    """All ways the ground stretch through `clue_cell` can look: every simple path of exactly
    `number` ground cells that contains the clue cell.

    Returns (paths, complete). Each path is a tuple of cells in order (a path and its reverse
    are listed once). `complete` is False if there were more than `limit` of them."""
    rows, cols = puzzle.rows, puzzle.cols

    def ground_nbrs(cell):
        r, c = cell
        for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)):
            if 0 <= nb[0] < rows and 0 <= nb[1] < cols and nb not in puzzle.water:
                yield nb

    found = {}

    def grow(path, used):
        """Extend at the tail until the path has `number` cells."""
        if len(found) > limit:
            return
        if len(path) == number:
            key = frozenset(edge(path[i], path[i + 1]) for i in range(len(path) - 1))
            found.setdefault(key, tuple(path))
            return
        for nb in ground_nbrs(path[-1]):
            if nb not in used:
                path.append(nb)
                used.add(nb)
                grow(path, used)
                used.discard(nb)
                path.pop()

    def grow_head(head, used):
        """Choose the part of the stretch before the clue cell (written backwards), then
        hand over to `grow` for the part after it."""
        grow(list(reversed(head)), used)
        if len(head) < number:
            for nb in ground_nbrs(head[-1]):
                if nb not in used:
                    head.append(nb)
                    used.add(nb)
                    grow_head(head, used)
                    used.discard(nb)
                    head.pop()

    grow_head([clue_cell], {clue_cell})
    return list(found.values()), len(found) <= limit


def necessary_clauses(puzzle):
    """Clauses that every Water Walk solution satisfies, for the SAT-based enumerator."""
    def build(ev):
        clauses = []
        rows, cols = puzzle.rows, puzzle.cols

        def nbrs(cell):
            r, c = cell
            return [nb for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1))
                    if 0 <= nb[0] < rows and 0 <= nb[1] < cols and ev.var(cell, nb) is not None]

        # Rule 3: two chosen edges from a water cell to two water neighbours would put
        # 3 water cells in a row.
        for cell in puzzle.water:
            wet = [nb for nb in nbrs(cell) if nb in puzzle.water]
            for i in range(len(wet)):
                for j in range(i + 1, len(wet)):
                    clauses.append([-ev.var(cell, wet[i]), -ev.var(cell, wet[j])])

        # Rule 4: the ground stretch through a clue is one of finitely many candidate paths.
        for cell, number in puzzle.clues.items():
            ground_edges = [ev.var(cell, nb) for nb in nbrs(cell) if nb not in puzzle.water]
            if number == 1:          # a stretch of one cell: both loop neighbours are water
                clauses.extend([-v] for v in ground_edges)
                continue
            clauses.append(list(ground_edges))   # a stretch of 2 or more: some neighbour is ground
            paths, complete = stretch_candidates(puzzle, cell, number)
            if not complete:
                continue             # too many candidates: this clue is left to the lazy check
            selectors = []
            for path in paths:
                y = ev.fresh()
                selectors.append(y)
                inside = [ev.var(path[i], path[i + 1]) for i in range(len(path) - 1)]
                for v in inside:                 # the stretch uses every edge of the path ...
                    clauses.append([-y, v])
                # ... and it either stops at both ends, or (if the ends touch) closes up into
                # a loop made of ground cells only.
                first, last = path[0], path[-1]
                closing = ev.var(first, last) if last in nbrs(first) and len(path) >= 4 else None
                for end, inner in ((first, path[1]), (last, path[-2])):
                    for nb in nbrs(end):
                        if nb in puzzle.water or nb == inner:
                            continue
                        v = ev.var(end, nb)
                        if v == closing:
                            continue
                        clauses.append([-y, -v])
            clauses.append(selectors)            # one of the candidates is the real stretch
        return clauses
    return build


def wrong_stretches(puzzle):
    """Local reasons why a loop is not a solution, for the SAT-based enumerator.

    If a clue sits on a ground stretch of the wrong length, we return the clause
    "not (all edges inside the stretch, plus the two edges that leave it into water)".
    Any loop that contains all of those edges contains this very stretch, bounded by water
    at both ends, so it breaks the same clue. Hence no solution is excluded."""
    def explain(ev, loop):
        order = loop_cells(loop)
        if order is None:
            return None
        n = len(order)
        position = {cell: i for i, cell in enumerate(order)}
        clauses = []
        for run in cyclic_runs(order, lambda cell: not puzzle.is_water(cell)):
            if len(run) == n:
                continue  # the whole loop is ground: no local reason available
            if not any(puzzle.clues.get(cell) not in (None, len(run)) for cell in run):
                continue
            before = order[(position[run[0]] - 1) % n]
            after = order[(position[run[-1]] + 1) % n]
            chain = [before] + run + [after]
            clauses.append([-ev.var(chain[i], chain[i + 1]) for i in range(len(chain) - 1)])
        return clauses
    return explain


def solutions_fast(puzzle, stats=None):
    """Every solution exactly once (SAT based). Each one is confirmed by `is_solution`."""
    from .loopsat import enumerate_loops
    return enumerate_loops(puzzle.rows, puzzle.cols,
                           is_solution=lambda loop: is_solution(puzzle, loop),
                           extra_clauses=necessary_clauses(puzzle),
                           must_visit=puzzle.clues.keys(),
                           explain=wrong_stretches(puzzle), stats=stats)


def count_solutions_fast(puzzle, stats=None, stop_after=None):
    """Number of solutions. With stop_after=n the count stops as soon as it reaches n
    (useful when we only need to know whether there are more solutions than expected)."""
    count = 0
    for _ in solutions_fast(puzzle, stats):
        count += 1
        if stop_after is not None and count >= stop_after:
            break
    return count
