"""Counting Hamiltonian paths inside a small set of grid cells.

A Hamiltonian path of a cell set visits every cell exactly once, moving between
orthogonally adjacent cells. In All or Nothing, a region that the loop visits must be
covered by exactly such a path, so "how many ways can the loop cross this region from
cell a to cell b" is "how many Hamiltonian paths from a to b".
"""

import sys

sys.setrecursionlimit(100000)


def count_ham_paths(cells, start, end, stop_after=None):
    """Number of Hamiltonian paths of `cells` from `start` to `end`.

    With stop_after=n the search stops as soon as n paths have been found (returns n).
    Exhaustive depth-first search. A partial path is abandoned only when it provably cannot
    be completed: some unvisited cell can no longer be both entered and left, or the
    unvisited cells are no longer connected to the head of the path.
    """
    cells = sorted(cells)
    index = {cell: i for i, cell in enumerate(cells)}
    if start not in index or end not in index:
        return 0
    n = len(cells)
    nbrs = []
    for (r, c) in cells:
        nbrs.append([index[x] for x in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)) if x in index])
    s, t = index[start], index[end]
    if n == 1:
        return 1 if s == t else 0
    if s == t:
        return 0
    visited = [False] * n
    visited[s] = True
    count = 0

    def feasible(head, left):
        # every unvisited cell needs two usable neighbours (one if it is the end cell);
        # a neighbour is usable if it is unvisited or is the current head
        for v in range(n):
            if visited[v]:
                continue
            usable = 0
            for w in nbrs[v]:
                if not visited[w] or w == head:
                    usable += 1
            if usable < (1 if v == t else 2):
                return False
        # the unvisited cells must all be reachable from the head
        stack = [head]
        seen = {head}
        reached = 0
        while stack:
            v = stack.pop()
            for w in nbrs[v]:
                if not visited[w] and w not in seen:
                    seen.add(w)
                    reached += 1
                    stack.append(w)
        return reached == left

    def extend(head, left):
        nonlocal count
        if left == 0:
            if head == t:
                count += 1
            return
        if head == t:
            return
        if not feasible(head, left):
            return
        for w in nbrs[head]:
            if not visited[w]:
                visited[w] = True
                extend(w, left - 1)
                visited[w] = False
                if stop_after is not None and count >= stop_after:
                    return

    extend(s, n - 1)
    return count
