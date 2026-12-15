"""Internal consistency: solve_plain vs solve vs solve2 on random instances,
plus the paper's Theorem 24 (sharing number 1) and the note's Theorem 2
(every feature on exactly two tiles) against the exhaustive solver."""
import random, sys
import networkx as nx
from tiles_indep import Inst, replay, solve, solve_plain, solve2
from randinst import random_instance

rng = random.Random(20261119)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
dis = 0; yes = 0
for it in range(N):
    tiles = random_instance(rng, allow_empty=(it % 5 == 0))
    I = Inst(tiles)
    a, b, c = solve_plain(I), solve(I), solve2(I)
    for s in (a, b, c):
        if s is not None:
            assert replay(I, s)[0], (tiles, s)
    if not ((a is None) == (b is None) == (c is None)):
        dis += 1; print("SOLVER DISAGREE", tiles, a, b, c)
    yes += a is not None
print("three-solver check: %d instances, %d solvable, %d disagreements" % (N, yes, dis))

# also without the parity restriction (odd features => unsolvable)
dis = 0
for it in range(1000):
    n = rng.randint(2, 6); m = rng.randint(1, 6)
    tiles = [frozenset(f for f in range(m) if rng.random() < 0.5) for _ in range(n)]
    I = Inst(tiles)
    a, b, c = solve_plain(I), solve(I), solve2(I)
    if not ((a is None) == (b is None) == (c is None)):
        dis += 1; print("SOLVER DISAGREE (free)", tiles, a, b, c)
print("three-solver check, unrestricted parity: 1000 instances, %d disagreements" % dis)


def thm24(tiles):
    """Paper Thm 24: Eulerian trail of the structure graph starting and ending
    on tile vertices (isolated empty tiles ignored)."""
    G = nx.Graph()
    for i, t in enumerate(tiles):
        for f in t:
            G.add_edge(("T", i), ("F", f))
    if G.number_of_edges() == 0:
        return True
    if not nx.is_connected(G):
        return False
    odd = [v for v, d in G.degree() if d % 2]
    if len(odd) == 0:
        return True
    return len(odd) == 2 and all(v[0] == "T" for v in odd)


def thm2(tiles):
    """Note Thm 2: S = share graph on non-empty tiles has an Eulerian trail."""
    S = nx.Graph()
    for i, t in enumerate(tiles):
        if t:
            S.add_node(i)
    for i in S.nodes():
        for j in S.nodes():
            if i < j and tiles[i] & tiles[j]:
                S.add_edge(i, j)
    if S.number_of_nodes() == 0:
        return True
    if not nx.is_connected(S):
        return False
    return sum(1 for _, d in S.degree() if d % 2) in (0, 2)


# Theorem 24 on random sharing-number-1 instances (any parity)
cnt = bad = ysum = 0
while cnt < 3000:
    n = rng.randint(2, 7); m = rng.randint(1, 9)
    tiles = [set() for _ in range(n)]
    for f in range(m):
        k = rng.choice([1, 2, 2, 2, 3, 4, 4])
        for i in rng.sample(range(n), min(k, n)):
            tiles[i].add(f)
    I = Inst(tiles)
    if I.sharing_number() > 1:
        continue
    cnt += 1
    s = solve_plain(I) is not None
    ysum += s
    if s != thm24(tiles):
        bad += 1; print("THM24 MISMATCH", tiles, s)
print("paper Thm 24 vs solve_plain: %d sharing-1 instances, %d solvable, %d mismatches" % (cnt, ysum, bad))

# Note Theorem 2 on random instances with every feature on exactly two tiles
cnt = bad = ysum = 0
while cnt < 3000:
    n = rng.randint(2, 7); m = rng.randint(1, 10)
    tiles = [set() for _ in range(n)]
    for f in range(m):
        i, j = rng.sample(range(n), 2)
        tiles[i].add(f); tiles[j].add(f)
    if rng.random() < 0.2 and n >= 3:   # sometimes a duplicated pair of tiles
        tiles.append(set()); tiles.append(set())
        for f in range(m, m + rng.randint(1, 3)):
            tiles[-1].add(f); tiles[-2].add(f)
        if rng.random() < 0.7:
            g = m + 10; tiles[-1].add(g); tiles[rng.randrange(n)].add(g)
            g = m + 11; tiles[-2].add(g); tiles[rng.randrange(n)].add(g)
    I = Inst(tiles)
    cnt += 1
    s = solve_plain(I) is not None
    ysum += s
    if s != thm2(tiles):
        bad += 1; print("THM2 MISMATCH", tiles, s)
print("note Thm 2 vs solve_plain: %d instances, %d solvable, %d mismatches" % (cnt, ysum, bad))

# the two concrete examples of the note's Section 4 remark
ex = [set("a1 a2 b1 b2 c1 c2".split()), {"a1", "a2"}, {"b1", "b2"}, {"c1", "c2"}]
print("note Sec.4 example: solvable=%s thm24-structure-graph=%s thm2=%s" % (
    solve_plain(Inst(ex)) is not None, thm24(ex), thm2(ex)))
