"""Level-k arithmetical restoration with addition ("bookworm arithmetic").

Definitions follow Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara,
"A Bookworm Climbs up the Polynomial Hierarchy" (FUN 2026), Sections 2.1 and 4.1.

An instance is a written addition of two m-digit numbers in base n:

    columns[i] = (a, b, s)   for i = 0 .. m-1, least significant column first
                             a, b = cells of the two addends, s = cell of the sum
    top                      the (m+1)-th cell of the sum (the paper's alpha); ('d', 0) if the
                             sum has only m digits

A cell is ('d', v) for a written digit v, or ('b', j) for a blank of level j >= 1.
A filling of all blanks is VALID if, with carry c_0 = 0,
    a_i + b_i + c_i = s_i + n * c_{i+1}   for every column,   and   c_m = top.

Level-k question (Definition 5 of the paper):
    EXISTS v_k  EXISTS! v_{k-1}  ...  EXISTS! v_1 :  the filling is valid,
where v_j is the list of all level-j blanks and EXISTS! means "there is exactly one".
For k = 1 this is "can the puzzle be completed"; "EXISTS! v_1" alone is "the puzzle has a
unique solution".
"""
from __future__ import annotations

import itertools


# ----------------------------------------------------------------------------------------
# instances
# ----------------------------------------------------------------------------------------
def D(v):
    return ("d", v)


def B(level):
    return ("b", level)


def make(base, columns, top=("d", 0)):
    return (base, tuple(tuple(c) for c in columns), top)


def all_columns(inst):
    """The m columns plus the boundary column (0, 0, top), whose carry-out must be 0."""
    base, cols, top = inst
    return [tuple(c) for c in cols] + [(("d", 0), ("d", 0), top)]


def blanks(inst, level=None):
    out = []
    for i, col in enumerate(all_columns(inst)):
        for r, c in enumerate(col):
            if c[0] == "b" and (level is None or c[1] == level):
                out.append((i, r))
    return out


def max_level(inst):
    return max([c[1] for col in all_columns(inst) for c in col if c[0] == "b"], default=0)


def check_instance(inst, k=None):
    """Raise ValueError unless `inst` is a well-formed instance: base >= 2, three cells per
    column, every written digit in 0..base-1, every blank of a level >= 1 (and <= k if k is
    given).  The solvers call this first, so that malformed input is refused and not answered."""
    base = inst[0]
    if not isinstance(base, int) or base < 2:
        raise ValueError("the base must be an integer >= 2")
    if k is not None and (not isinstance(k, int) or k < 1):
        raise ValueError("the level k must be an integer >= 1")
    for col in all_columns(inst):
        if len(col) != 3:
            raise ValueError("a column must have three cells")
        for c in col:
            if not (isinstance(c, tuple) and len(c) == 2):
                raise ValueError(f"a cell must be a pair ('d', digit) or ('b', level), not {c!r}")
            if c[0] == "d":
                if not isinstance(c[1], int) or not 0 <= c[1] < base:
                    raise ValueError(f"written digit {c[1]!r} is not a digit in base {base}")
            elif c[0] == "b":
                if not isinstance(c[1], int) or c[1] < 1:
                    raise ValueError("the level of a blank must be an integer >= 1")
                if k is not None and c[1] > k:
                    raise ValueError(f"a blank has level {c[1]}, above k = {k}")
            else:
                raise ValueError(f"unknown cell {c!r}")


def filling_fits(inst, filling, level):
    """True iff `filling` assigns a digit of the base to every blank of the given level and to
    no other cell.  (The test scripts use this together with the definition to check a
    filling that a solver returns: is_valid itself does not look at the range of the digits.)"""
    base = inst[0]
    return (isinstance(filling, dict) and set(filling) == set(blanks(inst, level))
            and all(isinstance(v, int) and 0 <= v < base for v in filling.values()))


def is_valid(inst, filling):
    """filling: dict (column index, row) -> digit, for every blank."""
    base = inst[0]
    cols = all_columns(inst)
    carry = 0
    for i, col in enumerate(cols):
        a, b, s = (c[1] if c[0] == "d" else filling[(i, r)] for r, c in enumerate(col))
        total = a + b + carry
        if total % base != s:
            return False
        carry = total // base
    return carry == 0            # the boundary column must not produce a carry


# ----------------------------------------------------------------------------------------
# brute force: the definition, evaluated literally
# ----------------------------------------------------------------------------------------
def brute_exactly_one(inst, j, filling=None):
    """Truth value of  EXISTS! v_j ... EXISTS! v_1 : valid,  given digits (`filling`) for all
    blanks of level above j.  Exponential time."""
    base = inst[0]
    filling = dict(filling or {})
    by_level = {h: blanks(inst, h) for h in range(1, j + 1)}

    def exactly_one(h, f):
        if h == 0:
            return is_valid(inst, f)
        found = 0
        for digits in itertools.product(range(base), repeat=len(by_level[h])):
            f2 = dict(f)
            f2.update(zip(by_level[h], digits))
            if exactly_one(h - 1, f2):
                found += 1
                if found > 1:
                    return False
        return found == 1

    return exactly_one(j, filling)


def brute_force(inst, k):
    """Truth value of  EXISTS v_k EXISTS! v_{k-1} ... EXISTS! v_1 : valid.  Exponential time."""
    base = inst[0]
    check_instance(inst, k)
    top_blanks = blanks(inst, k)
    for digits in itertools.product(range(base), repeat=len(top_blanks)):
        f = dict(zip(top_blanks, digits))
        if (is_valid(inst, f) if k == 1 else brute_exactly_one(inst, k - 1, f)):
            return True
    return False


def count_solutions(inst):
    """Exact number of valid fillings when every blank is treated as a level-1 blank (no cap)."""
    base = inst[0]
    cols = all_columns(inst)
    ways = [1, 0]
    for i, col in enumerate(cols):
        new = [0, 0]
        free = [r for r, c in enumerate(col) if c[0] == "b"]
        for digits in itertools.product(range(base), repeat=len(free)):
            d = dict(zip(free, digits))
            a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
            for cin in (0, 1):
                total = a + b + cin
                if ways[cin] and total % base == s:
                    new[total // base] += ways[cin]
        ways = new
    return ways[0]


# ----------------------------------------------------------------------------------------
# the polynomial-time algorithm: a tower of counters capped at 2
# ----------------------------------------------------------------------------------------
# State of level 1:  (w0, w1), where w_c = min(2, number of ways to fill the level-1 blanks of
#                    the columns read so far that end with carry c).
# State of level j:  a frozenset of pairs (state of level j-1, count) with count in {1, 2}:
#                    count = min(2, number of ways to fill the level-j blanks of the columns read
#                    so far that put level j-1 into that state).  States with count 0 are omitted.
# In both cases the digits of all blanks of higher level are fixed.
CAP = 2


def _initial(j):
    return (1, 0) if j == 1 else frozenset({(_initial(j - 1), 1)})


def _accepting(j, state):
    """Is 'EXISTS! v_j ... EXISTS! v_1 : valid' true, given the final state of level j?"""
    if j == 1:
        return state[0] == 1
    total = 0
    for sub, count in state:
        if _accepting(j - 1, sub):
            total = min(CAP, total + count)
    return total == 1


class Tower:
    def __init__(self, inst):
        self.base = inst[0]
        self.cols = all_columns(inst)
        self.last = len(self.cols) - 1
        self.memo = {}
        self.steps = 0

    def _fillings(self, ci, level, fixed):
        rows = [r for r, c in enumerate(self.cols[ci]) if c == ("b", level)]
        for digits in itertools.product(range(self.base), repeat=len(rows)):
            d = dict(fixed)
            d.update(zip(rows, digits))
            yield d

    def step(self, j, state, ci, fixed_items=()):
        """Read column ci at level j; `fixed_items` are the digits of its blanks of level > j."""
        key = (j, state, ci, fixed_items)
        hit = self.memo.get(key)
        if hit is not None:
            return hit
        self.steps += 1
        fixed = dict(fixed_items)
        col = self.cols[ci]
        if j == 1:
            new = [0, 0]
            for d in self._fillings(ci, 1, fixed):
                a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                for cin in (0, 1):
                    if state[cin]:
                        total = a + b + cin
                        if total % self.base == s:
                            cout = total // self.base
                            if ci == self.last and cout != 0:
                                continue
                            new[cout] = min(CAP, new[cout] + state[cin])
            result = (new[0], new[1])
        else:
            new = {}
            for d in self._fillings(ci, j, fixed):
                items = tuple(sorted(d.items()))
                for sub, count in state:
                    nxt = self.step(j - 1, sub, ci, items)
                    new[nxt] = min(CAP, new.get(nxt, 0) + count)
            result = frozenset(new.items())
        self.memo[key] = result
        return result


def solve(inst, k, stats=None):
    """Level-k question by the tower algorithm.  Returns (answer, witness): if the answer is
    yes, `witness` is a filling of the level-k blanks (dict (column, row) -> digit) for which
    the remaining statement  EXISTS! v_{k-1} ... EXISTS! v_1 : valid  holds (for k = 1: a valid
    filling of the whole puzzle).  Polynomial time for every fixed k."""
    check_instance(inst, k)
    tower = Tower(inst)
    ncols = len(tower.cols)
    widest = 1
    witness = None
    if k == 1:
        # existence: per carry, the capped number of fillings and one example filling.  The
        # examples are kept as back-pointers (parent node, column, digits of that column), so
        # that nothing is copied from column to column.
        ROOT = -1                                         # node of the empty filling
        nodes = []
        state = (1, 0)
        example = [ROOT, None]                            # carry -> node of one filling, or None
        for ci in range(ncols):
            col = tower.cols[ci]
            new_example = [None, None]
            for d in tower._fillings(ci, 1, {}):
                a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                for cin in (0, 1):
                    if example[cin] is None:
                        continue
                    total = a + b + cin
                    if total % tower.base == s:
                        cout = total // tower.base
                        if ci == tower.last and cout != 0:
                            continue
                        if new_example[cout] is None:
                            nodes.append((example[cin], ci, d))
                            new_example[cout] = len(nodes) - 1
            state = tower.step(1, state, ci)
            example = new_example
        answer = state[0] > 0
        assert answer == (example[0] is not None)
        if answer:
            witness = {}
            node = example[0]
            while node != ROOT:
                node, ci, d = nodes[node]
                witness.update({(ci, r): v for r, v in d.items()})
    else:
        nodes = []                                        # back-pointers: (parent node, column, digits of that column)
        reach = {_initial(k - 1): None}                   # state -> node of one filling that leads to it
        for ci in range(ncols):
            nxt = {}
            for d in tower._fillings(ci, k, {}):
                items = tuple(sorted(d.items()))
                for state, node in reach.items():
                    to = tower.step(k - 1, state, ci, items)
                    if to not in nxt:
                        nodes.append((node, ci, d))
                        nxt[to] = len(nodes) - 1
            reach = nxt
            widest = max(widest, len(reach))
        answer = False
        for state, node in reach.items():
            if _accepting(k - 1, state):
                answer = True
                witness = {}
                while node is not None:
                    node, ci, d = nodes[node]
                    witness.update({(ci, r): v for r, v in d.items()})
                break
    if stats is not None:
        stats["steps"] = tower.steps
        stats["widest_reachable_set"] = widest
    return answer, witness


def decide(inst, k, stats=None):
    """Level-k question, decided by the tower algorithm. Polynomial time for every fixed k."""
    return solve(inst, k, stats)[0]


def fill(inst, digits):
    """The instance with the given blanks replaced by written digits.
    digits: dict (column index in all_columns order, row) -> digit."""
    base, cols, top = inst
    new_cols = [list(c) for c in cols]
    new_top = top
    m = len(cols)
    for (ci, r), v in digits.items():
        if ci < m:
            new_cols[ci][r] = ("d", v)
        else:
            assert r == 2
            new_top = ("d", v)
    return make(base, new_cols, new_top)


def exactly_one_statement(inst, j):
    """EXISTS! v_j ... EXISTS! v_1 : valid   (all blanks must have level <= j), by the tower."""
    check_instance(inst, j)
    tower = Tower(inst)
    state = _initial(j)
    for ci in range(len(tower.cols)):
        state = tower.step(j, state, ci)
    return _accepting(j, state)


def has_unique_solution(inst):
    """EXISTS! v_1 : valid   (all blanks must be level 1)."""
    check_instance(inst, 1)
    tower = Tower(inst)
    state = (1, 0)
    for ci in range(len(tower.cols)):
        state = tower.step(1, state, ci)
    return state[0] == 1


# ----------------------------------------------------------------------------------------
# the level-2 algorithm exactly as printed in Section 6.2 of the paper
# ----------------------------------------------------------------------------------------
def printed_level2(inst):
    """Vertices v_{i,b}; an edge v_{i-1,b} -> v_{i,b'} if SOME filling of the level-2 blanks of
    column i leaves EXACTLY ONE filling of its level-1 blanks consistent with carry-in b and
    carry-out b'.  Answer yes iff a path leads from carry 0 before the first column to carry 0
    after the last one."""
    base = inst[0]
    cols = all_columns(inst)
    last = len(cols) - 1
    reach = {0}
    for ci, col in enumerate(cols):
        r2 = [r for r, c in enumerate(col) if c == ("b", 2)]
        r1 = [r for r, c in enumerate(col) if c == ("b", 1)]
        nxt = set()
        for cin in reach:
            for cout in (0, 1):
                if ci == last and cout != 0:
                    continue
                for z in itertools.product(range(base), repeat=len(r2)):
                    ways = 0
                    for y in itertools.product(range(base), repeat=len(r1)):
                        d = dict(zip(r2, z))
                        d.update(zip(r1, y))
                        a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                        total = a + b + cin
                        if total % base == s and total // base == cout:
                            ways += 1
                    if ways == 1:
                        nxt.add(cout)
                        break
        reach = nxt
    return 0 in reach


# ----------------------------------------------------------------------------------------
# the level-2 algorithm of an earlier text by one of the paper's authors: Y. Irino, master's
# thesis, JAIST, March 2025, proof of Theorem 4.2, transcribed into the model of the FUN paper
# (no leading-zero rule).  That it is an earlier form of the paper's algorithm is an inference.
# ----------------------------------------------------------------------------------------
def thesis_level2(inst):
    """Every edge (carry in -> carry out) of a column gets a label.
    Column without level-2 blanks ("white"): the number of fillings of its level-1 blanks.
    Then, for each carry-in, if both outgoing edges are non-zero both are set to 0, and any
    edge with label 2 or more is set to 0.
    Column with a level-2 blank ("black"): label 1 if SOME filling of its level-2 blanks leaves
    exactly one filling of its level-1 blanks, else 0.
    Answer yes iff a path from carry 0 to carry 0 has all labels equal to 1."""
    base = inst[0]
    cols = all_columns(inst)
    last = len(cols) - 1
    reach = {0}
    for ci, col in enumerate(cols):
        r2 = [r for r, c in enumerate(col) if c == ("b", 2)]
        r1 = [r for r, c in enumerate(col) if c == ("b", 1)]
        label = {}
        for cin in (0, 1):
            for cout in (0, 1):
                if ci == last and cout != 0:
                    label[cin, cout] = 0
                    continue
                best = 0
                for z in itertools.product(range(base), repeat=len(r2)):
                    ways = 0
                    for y in itertools.product(range(base), repeat=len(r1)):
                        d = dict(zip(r2, z))
                        d.update(zip(r1, y))
                        a, b, s = (c[1] if c[0] == "d" else d[r] for r, c in enumerate(col))
                        total = a + b + cin
                        if total % base == s and total // base == cout:
                            ways += 1
                    if r2:
                        if ways == 1:
                            best = 1
                            break
                    else:
                        best = ways
                label[cin, cout] = best
        if not r2:
            pruned = dict(label)
            for cin in (0, 1):
                if label[cin, 0] != 0 and label[cin, 1] != 0:
                    pruned[cin, 0] = pruned[cin, 1] = 0
                for cout in (0, 1):
                    if label[cin, cout] >= 2:
                        pruned[cin, cout] = 0
            label = pruned
        reach = {cout for cin in reach for cout in (0, 1) if label[cin, cout] == 1}
    return 0 in reach


# ----------------------------------------------------------------------------------------
# reading and writing puzzles as text, for examples
# ----------------------------------------------------------------------------------------
def parse(base, addend1, addend2, total):
    """Strings, most significant digit first. A digit is written as itself (bases up to 10),
    '_' is a level-1 blank, and a letter A, B, C, ... is a blank of level 2, 3, 4, ...
    `total` may be one character longer than the addends."""
    def cell(ch):
        if ch == "_":
            return B(1)
        if ch.isalpha():
            return B(ord(ch.upper()) - ord("A") + 2)
        return D(int(ch))
    m = len(addend1)
    assert len(addend2) == m and len(total) in (m, m + 1)
    top = cell(total[0]) if len(total) == m + 1 else D(0)
    body = total[-m:]
    cols = [(cell(addend1[m - 1 - i]), cell(addend2[m - 1 - i]), cell(body[m - 1 - i])) for i in range(m)]
    return make(base, cols, top)
