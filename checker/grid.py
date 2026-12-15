"""Shared building blocks for loop puzzles on a square grid.

Conventions used everywhere in this project
-------------------------------------------
* A cell is a pair (r, c): row r counted from the top, column c counted from the left,
  both starting at 0.
* The loop is drawn through cell centres. One unit segment of the loop joins two
  orthogonally adjacent cells. We call it an edge and store it as a pair (a, b) of cells
  with a < b, so that the same segment always has the same name.
* A solution is a set of edges that forms exactly one closed loop: no branches, no
  crossings, no loose ends. Direction and starting point are NOT part of a solution;
  two drawings are the same solution exactly when they use the same set of edges.
"""

from collections import defaultdict


def edge(a, b):
    """The loop segment joining adjacent cells a and b, in its canonical form."""
    return (a, b) if a < b else (b, a)


def neighbours(cell, rows, cols):
    """The orthogonally adjacent cells of `cell` that lie on a rows x cols board."""
    r, c = cell
    if r > 0:
        yield (r - 1, c)
    if c < cols - 1:
        yield (r, c + 1)
    if r < rows - 1:
        yield (r + 1, c)
    if c > 0:
        yield (r, c - 1)


def adjacency(edges):
    """For each cell touched by `edges`, the list of cells it is joined to."""
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def loop_cells(edges):
    """If `edges` is exactly one closed loop, return its cells in walking order.

    Returns None if the drawing is empty, has a branch, a crossing or a loose end
    (some cell touched by 1, 3 or 4 segments), or consists of more than one loop.
    """
    if not edges:
        return None
    adj = adjacency(edges)
    if any(len(nbrs) != 2 for nbrs in adj.values()):
        return None
    start = min(adj)
    order = [start]
    prev, cur = start, adj[start][0]
    while cur != start:
        order.append(cur)
        a, b = adj[cur]
        prev, cur = cur, (a if a != prev else b)
    if len(order) != len(adj):
        return None  # the walk closed up without covering every segment: several loops
    return order


def cyclic_runs(order, predicate):
    """Split a closed walk into maximal runs of consecutive cells satisfying `predicate`.

    `order` lists the cells of a loop in walking order (the last cell is joined back to
    the first). The result is a list of runs, each a list of cells. A run may wrap around
    the end of the list. If every cell satisfies the predicate the whole loop is one run.
    """
    flags = [bool(predicate(cell)) for cell in order]
    if all(flags):
        return [list(order)]
    if not any(flags):
        return []
    k = flags.index(False)  # rotate so we start just after a cell that breaks the run
    rotated = order[k:] + order[:k]
    rflags = flags[k:] + flags[:k]
    runs, current = [], []
    for cell, ok in zip(rotated, rflags):
        if ok:
            current.append(cell)
        elif current:
            runs.append(current)
            current = []
    if current:
        runs.append(current)
    return runs


def edges_of_walk(order):
    """The edge set of the closed loop that visits the cells of `order` in turn."""
    n = len(order)
    return frozenset(edge(order[i], order[(i + 1) % n]) for i in range(n))
