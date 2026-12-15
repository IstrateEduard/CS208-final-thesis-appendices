"""A fast exact loop enumerator: a SAT solver plus an independent validator.

How it works
------------
One true/false variable per possible loop segment (edge). The SAT solver is given only
clauses that every solution must satisfy:
  * every cell is touched by 0 or 2 chosen edges (so the chosen edges form closed loops);
  * the cells in `must_visit` are touched by 2 chosen edges;
  * puzzle-specific clauses supplied by the caller, each a necessary condition.
The solver proposes a drawing, which is a set of disjoint closed loops. Each of those loops
is handed to the puzzle's own validator. A loop that passes is reported. Then, for every
loop L in the drawing, the clause "not all edges of L" is added, and the solver is asked again.

Why the answer is complete
--------------------------
A solution S is one closed loop that satisfies all the starting clauses, so "exactly the
edges of S" is a drawing the solver can propose. A clause "not all edges of L" only rules
out drawings that contain the whole loop L. S contains the whole of L only when L = S
(a closed loop cannot properly contain another). So S can never be ruled out before S itself
has been proposed and reported. The search stops when no drawing is left, so by then every
solution has been reported. Every reported loop passed the validator, so nothing wrong is
reported either. The only things to trust are the validator and the claim that each
starting clause is a necessary condition.
"""

from itertools import combinations

from pysat.solvers import Solver

from .grid import adjacency, edge, neighbours


class EdgeVars:
    """Numbers the edges of a rows x cols grid 1, 2, 3, ... for the SAT solver."""

    def __init__(self, rows, cols, forbidden=()):
        self.rows, self.cols = rows, cols
        self.of_edge, self.edges = {}, []
        forbidden = set(forbidden)
        for r in range(rows):
            for c in range(cols):
                for nb in ((r, c + 1), (r + 1, c)):
                    if nb[0] < rows and nb[1] < cols:
                        e = edge((r, c), nb)
                        if e not in forbidden:
                            self.edges.append(e)
                            self.of_edge[e] = len(self.edges)

        self.next_free = len(self.edges) + 1

    def var(self, a, b):
        """The variable of the edge between adjacent cells a and b (None if it is forbidden)."""
        return self.of_edge.get(edge(a, b))

    def fresh(self):
        """A new helper variable that does not stand for an edge."""
        v = self.next_free
        self.next_free += 1
        return v

    def at(self, cell):
        """Variables of all edges that touch `cell`."""
        out = []
        for nb in neighbours(cell, self.rows, self.cols):
            v = self.var(cell, nb)
            if v is not None:
                out.append(v)
        return out


def degree_clauses(ev, must_visit=()):
    clauses = []
    must_visit = set(must_visit)
    for r in range(ev.rows):
        for c in range(ev.cols):
            vs = ev.at((r, c))
            for trio in combinations(vs, 3):          # never 3 or 4 edges at a cell
                clauses.append([-v for v in trio])
            for v in vs:                              # never exactly 1 edge at a cell
                clauses.append([-v] + [w for w in vs if w != v])
            if (r, c) in must_visit:                  # at least 1, hence exactly 2
                clauses.append(list(vs))
    clauses.append([ev.of_edge[e] for e in ev.edges])  # the drawing is not empty
    return clauses


def split_into_loops(edges):
    """Split a drawing in which every touched cell has exactly 2 edges into its loops."""
    adj = adjacency(edges)
    seen, loops = set(), []
    for start in adj:
        if start in seen:
            continue
        loop_edges = []
        prev, cur = None, start
        while True:
            seen.add(cur)
            a, b = adj[cur]
            nxt = a if a != prev else b
            if prev is None:
                nxt = a
            loop_edges.append(edge(cur, nxt))
            prev, cur = cur, nxt
            if cur == start:
                break
        loops.append(frozenset(loop_edges))
    return loops


def enumerate_loops(rows, cols, is_solution, extra_clauses=None, must_visit=(), forbidden=(),
                    explain=None, stats=None, solver_name='cadical153'):
    """Yield every closed loop on the grid that `is_solution` accepts, each exactly once.

    extra_clauses(ev)  may return additional clauses over the edge variables. Each MUST be a
                       necessary condition for being a solution.
    must_visit         cells that every solution passes through.
    explain(ev, loop)  optional. Called for a proposed loop that is NOT a solution. It may
                       return clauses that (a) the proposed loop violates and (b) every
                       solution satisfies -- a local reason why the loop is wrong, so that
                       all other loops sharing the same local defect are ruled out at once.
    stats              optional dict that receives counters.

    Clauses added while searching, and why none of them can remove a solution S
    (S is a single closed loop that passes through every must_visit cell):
      1. "not all edges of L", for a loop L that was just reported, or that is not a solution.
         S contains all edges of L only if S = L.
      2. Cut clauses, for a proposed loop L that misses some must_visit cell m. Let X be the
         cells of L. If S uses an edge inside X, then S has a cell in X and also passes through
         m outside X, so S uses some edge with exactly one end in X ("crosses the cut").
         For each edge e of L we add: "not e, or some cut edge". If L itself contains a
         must_visit cell, S certainly has a cell in X, and we add simply: "some cut edge".
      3. The clauses returned by `explain` (the caller argues their soundness).
    """
    ev = EdgeVars(rows, cols, forbidden)
    clauses = degree_clauses(ev, must_visit)
    if extra_clauses is not None:
        clauses.extend(extra_clauses(ev))
    must = set(must_visit)
    counters = {'solver_calls': 0, 'loops_examined': 0, 'explained': 0, 'cuts': 0, 'blocked_whole': 0}

    def publish():
        if stats is not None:
            stats.update(counters)

    with Solver(name=solver_name, bootstrap_with=clauses) as solver:
        while solver.solve():
            counters['solver_calls'] += 1
            model = solver.get_model()
            chosen = {e for e in ev.edges if model[ev.of_edge[e] - 1] > 0}
            for loop in split_into_loops(chosen):
                counters['loops_examined'] += 1
                whole = [-ev.of_edge[e] for e in loop]
                if is_solution(loop):
                    yield loop
                    solver.add_clause(whole)
                    continue
                progressed = False
                reasons = explain(ev, loop) if explain is not None else None
                for clause in reasons or ():
                    # keep a reason only if the proposed drawing really violates it
                    if all((lit > 0) != (ev.edges[abs(lit) - 1] in chosen) for lit in clause):
                        solver.add_clause(clause)
                        progressed = True
                if progressed:
                    counters['explained'] += 1
                cells = {cell for e in loop for cell in e}
                if must - cells:
                    cut = [v for e, v in ev.of_edge.items() if (e[0] in cells) != (e[1] in cells)]
                    if must & cells:
                        solver.add_clause(cut)
                    else:
                        for e in loop:
                            solver.add_clause([-ev.of_edge[e]] + cut)
                    counters['cuts'] += 1
                    progressed = True
                if not progressed:
                    solver.add_clause(whole)
                    counters['blocked_whole'] += 1
            publish()
    publish()
