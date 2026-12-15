# Teleport-free Tiles is NP-complete

Draft v0.2, 19 November 2026.

**Status.** Proof written by an AI assistant (Claude). Checked by exhaustive computation on
small cases (Section 8) and read by independent AI referees whose reports are in
`research/tiles/verification/` (Section 9). **Not yet checked by a human expert.**
Companion note: `tiles_sharing2.md` (the same result with sharing number 2).

This note settles the question left open by Alberti, Chierichetti, Giacchini, Muscillo,
Panconesi and Tani in "Man, These New York Times Games Are Hard! A Computational Perspective"
(FUN 2026; arXiv:2509.10846). Their Conclusions say:

> "The main unsolved problem raised in this paper is determining the complexity of deciding
> whether a Tiles instance with arbitrary sharing number is solvable without teleport moves."

Answer: the problem is NP-complete. So it has a polynomial-time algorithm only if P = NP.

## 1. The problem

* An **instance** is a set F of *features* and a multiset of *tiles* T_1, ..., T_n, each a
  subset of F (the paper's Definition 21). Its *size* is the sum of the |T_i|. Empty tiles are
  allowed and never matter.
* A **standard move** goes from the current tile X to a different tile Y such that X and Y
  share at least one feature that has not been deleted from either of them. The move deletes
  **all** features that are currently on both X and Y, from both tiles. (A move to a tile
  that shares no live feature is what the paper calls a teleport.)
* The player starts on any tile and may return to tiles visited before. The instance is
  **solvable without teleports** if some sequence of standard moves deletes every feature
  from every tile.
* The **sharing number** is the maximum of |T_i ∩ T_j| over i != j (Definition 23).

TELEPORT-FREE TILES: given an instance, is it solvable without teleports?

The conference version uses the phrase "solvable without teleport moves" without a separate
formal definition. The definition above is the one used in the proof of the paper's
sharing-number-1 theorem in the arXiv version, which speaks of "a valid sequence of standard
(non-teleport) moves that deletes all the features" (`references/paper_2509.10846_source/main.tex`,
proof of the last theorem of the Tiles section). One referee also checked by program that,
with this definition, the paper's sharing-number-1 theorem and its with-teleports theorem
hold on two exhaustive families of small instances and on random ones (Section 9).

## 2. Results

**Theorem 1.** TELEPORT-FREE TILES is NP-complete. It stays NP-complete for instances in
which simultaneously

* every feature is on exactly 2 or exactly 4 tiles,
* every tile has 2 or 5 features,
* the sharing number is 4,
* no two tiles are equal as sets.

**Theorem 4 (companion note `tiles_sharing2.md`).** TELEPORT-FREE TILES is NP-complete
already for sharing number 2. With the paper's theorem for sharing number 1 this is a
complete dichotomy: linear time for sharing number 1, NP-complete for every bound >= 2.

**Theorem 2 (an easy case).** If every feature is on exactly two tiles, TELEPORT-FREE TILES
is decidable in linear time, for any sharing number.

So: all features on exactly two tiles is easy; features on two or four tiles is already
hard. (A feature on an odd number of tiles makes the instance unsolvable, by the paper's
parity argument.)

**Proposition 6 (twin features).** If two features are on exactly the same tiles, removing
one of them does not change the answer. Hence the paper's linear-time algorithm applies
whenever the sharing number is 1 *after* such duplicates are removed.

Theorem 1 follows from membership in NP (Section 3), Theorem 3, and the NP-completeness of
HAMILTONIAN CYCLE in cubic graphs (Garey, Johnson and Tarjan 1976, who prove it for planar,
cubic, 3-connected graphs; such graphs are simple).

**Theorem 3.** Let G be a simple graph with at least 2 vertices and let I(G) be the instance
of Section 5. Then I(G) is solvable without teleports if and only if G has a spanning closed
trail (a closed walk that uses no edge twice and visits every vertex). If G has maximum
degree at most 3, this holds if and only if G has a Hamiltonian cycle.

Deciding whether a graph has a spanning closed trail is itself a classical NP-complete
problem (Pulleyblank 1979), so Theorem 3 gives NP-hardness directly; the cubic case is used
to get the parameters listed in Theorem 1.

## 3. Three basic facts about any teleport-free solution

Fix an instance and a sequence of standard moves that clears it (a *solution*).
N(f) denotes the set of tiles that contain feature f. Tiles are counted as elements of the
multiset: two equal tiles are two different tiles.

**Fact 1 (each pair of tiles is used at most once).** After a move between X and Y, no
feature is on both X and Y, and features never come back. A later move between X and Y would
delete nothing, so it would not be a standard move.

Let P be the graph whose vertices are the tiles and whose edges are the pairs {X, Y} used by
the solution. By Fact 1 the solution is a *trail* in P that uses every edge of P exactly
once. Consequently:

* (parity) every tile has even degree in P, except possibly the first and the last tile of
  the walk, which both have odd degree if they are different tiles. In particular at most
  two tiles have odd degree in P;
* (connectivity) all edges of P lie in one connected component. Every non-empty tile is an
  endpoint of some edge of P, because it has to be visited to lose its features.

**Fact 2 (partners).** Let f be a feature and X a tile in N(f). The feature f is deleted
from X at exactly one move. That move is between X and a tile Y on which f is also still
present, and it deletes f from Y as well. Call Y the *partner* of X for f, written p_f(X).
Then p_f(X) is in N(f), p_f(X) != X, and p_f(p_f(X)) = X. So p_f pairs up the tiles of N(f).

**Fact 3 (degree = number of distinct partners).** Every move at a tile X deletes at least
one feature f of X, and then the other tile is p_f(X). Conversely {X, p_f(X)} is an edge of
P for every f in X. Hence the set of neighbours of X in P is exactly { p_f(X) : f in X },
and deg_P(X) is the number of *distinct* partners of X.

**Membership in NP.** By Fact 1 a solution has at most n(n-1)/2 moves (also at most
size/2, since each move deletes at least two feature occurrences). Given the sequence of
tiles, one simulates the rules in polynomial time.

## 4. Two easy cases

### 4.1 Proof of Theorem 2

Suppose every feature is on exactly two tiles. Let S be the simple graph on the non-empty
tiles in which X and Y are adjacent iff they share at least one feature.

*Claim: the instance is solvable without teleports iff S has an Eulerian trail (S is
connected and has 0 or 2 vertices of odd degree). If all tiles are empty there is nothing to
do and the instance counts as solved.*

If f is on X and Y only, then p_f(X) = Y, so every edge of S is an edge of P; and every edge
of P joins two tiles with a common feature, so P = S. By Fact 1 a solution is an Eulerian
trail of S. Conversely, walk along an Eulerian trail of S. When the walk uses the edge {X, Y}
for the (only) time, every feature shared by X and Y is still on both, since the only move
that can delete it is a move between X and Y. So the move is standard and deletes all
features shared by X and Y. At the end every feature has been deleted.

The degree of X in S is the number of *different* tiles that share a feature with X, not
|X|; after bucketing the features by their pair of tiles, the Euler condition is checked in
linear time. ∎

The paper's structure graph (tiles and features as vertices) does not give the right test
here. X = {a1,a2,b1,b2,c1,c2}, {a1,a2}, {b1,b2}, {c1,c2}: the structure graph is Eulerian, S
is a claw, and the puzzle is not solvable. In the other direction, {a}, {a,b,c}, {b,c,d},
{d}: S is a path and the puzzle is solvable, while the structure graph has four tile
vertices of odd degree.

### 4.2 Proof of Proposition 6

Let f and g be on exactly the same tiles. Consider any sequence of moves (standard or not).
By induction on the moves, f is on a tile if and only if g is: a move between X and Y
deletes f from X iff f is on both X and Y, iff g is on both, iff it deletes g from X. So a
move deletes something in the original instance iff it deletes something after g has been
removed everywhere, and the board is empty in one iff it is empty in the other. ∎

If every feature is on exactly two tiles and duplicates are removed, two tiles share at most
one feature, so Theorem 2 also follows from Proposition 6 and the paper's theorem. The hard
instances of Theorems 1 and 4 contain no two features on the same set of tiles.

## 5. The construction

Let G = (V, E) be a simple graph. The instance I(G) has three tiles per vertex v:

    A_v = { a_v, c_v } ∪ { f_e : e is an edge at v }
    B_v = { a_v, d_v } ∪ { f_e : e is an edge at v }
    C_v = { c_v, d_v }

So the features are a_v (on A_v, B_v), c_v (on A_v, C_v), d_v (on B_v, C_v) for each vertex
v, and f_e (on A_u, B_u, A_v, B_v) for each edge e = uv. I(G) has 3|V| tiles and size
6|V| + 4|E|, and is computable in polynomial (indeed linear) time.

Intersections, used throughout:

* A_v ∩ B_v = { a_v } ∪ { f_e : e at v };  A_v ∩ C_v = { c_v };  B_v ∩ C_v = { d_v };
* for u != v, a tile of {A_u, B_u} and a tile of {A_v, B_v} share exactly f_uv if uv is an
  edge and nothing otherwise;  C_u shares nothing with any tile of another vertex.

If G is cubic: every feature is on 2 or 4 tiles, tiles have 5 or 2 features, the sharing
number is 4, and no two tiles are equal (A_v has c_v, B_v has d_v).

## 6. Proof of Theorem 3

### 6.1 A solution gives a spanning closed trail

Take a teleport-free solution of I(G), with P and the partner maps as in Section 3.

*Forced edges.* p_{a_v}(A_v) = B_v, p_{c_v}(A_v) = C_v, p_{d_v}(B_v) = C_v. So A_vB_v, A_vC_v
and B_vC_v are edges of P for every v.

*Edge features.* Let e = uv. N(f_e) = {A_u, B_u, A_v, B_v} and p_{f_e} pairs these four tiles
up. Four tiles can be paired up in exactly three ways, so exactly one of the following holds:

* (idle)   p(A_u) = B_u and p(A_v) = B_v;
* (active) p(A_u) is one of A_v, B_v and p(B_u) is the other one (two ways).

Being idle or active is a property of the edge e, the same seen from u and from v.

Let H be the set of active edges and s_v the number of active edges at v.

*Degrees.* By Fact 3 the neighbours of A_v in P are: B_v (from a_v, and from every idle
edge at v), C_v (from c_v), and one tile of {A_u, B_u} for each active edge vu. These are
2 + s_v different tiles, because G is simple: different active edges at v lead to different
vertices u, and u != v.
The same count holds for B_v. And C_v has exactly the two neighbours A_v and B_v. So

    deg_P(A_v) = deg_P(B_v) = 2 + s_v,     deg_P(C_v) = 2.

*Parity.* At most two tiles have odd degree in P. If s_v were odd for some v, then A_v and
B_v would be those two tiles, so s_w would be even for every other vertex w. But the sum of
all s_w is 2|H|, which is even: contradiction. Hence every s_v is even.

*Connectivity.* An edge of P joins a tile X to a partner p_f(X), and both contain f. Tiles of
different vertices u, v have nothing in common except f_uv (Section 5), so the only edges of
P between tiles of different vertices are the two edges created by an active edge uv. P is
connected and contains all 3|V| tiles (none is empty). Contracting the three tiles of each
vertex to a point maps a path of P to a walk in (V, H). Therefore the graph (V, H) is
connected; since |V| >= 2 this also gives s_v >= 1, hence s_v >= 2, for every v.

So (V, H) is a connected spanning subgraph of G in which every degree is even. By Euler's
theorem it has an Eulerian circuit, which is a spanning closed trail of G.

If G has maximum degree at most 3 then s_v = 2 for every v, so H is a connected 2-regular
spanning subgraph: a Hamiltonian cycle. ∎

### 6.2 A spanning closed trail gives a solution

Let v_1, e_1, v_2, e_2, ..., v_k, e_k, v_1 be a closed trail of G that visits every vertex
(e_j joins v_j and v_{j+1}, indices modulo k, and the e_j are distinct). Since G is simple
and has at least 2 vertices, k >= 3 and consecutive vertices are different. Let
H = {e_1, ..., e_k}. Play the following walk.

1. **A-round.** A_{v_1} -> A_{v_2} -> ... -> A_{v_k} -> A_{v_1}.
2. **Crossing.** A_{v_1} -> C_{v_1} -> B_{v_1}.
3. **B-round with detours.** Follow B_{v_1} -> B_{v_2} -> ... -> B_{v_k} -> B_{v_1}. Each time
   the walk arrives at a tile B_w with w != v_1 *for the first time*, insert the detour
   B_w -> C_w -> A_w -> B_w before continuing.
4. **Last move.** B_{v_1} -> A_{v_1}.

We check that every move is standard and that the board is empty at the end.

*A-round.* The j-th move is between A_{v_j} and A_{v_{j+1}}, which share only f_{e_j}. This
feature is still on both, because the only earlier moves were between A-tiles along other
edges of the trail. So the move deletes exactly f_{e_j}. After the A-round,
A_v = {a_v, c_v} ∪ {f_e : e at v, e not in H} for every v, and no B- or C-tile has changed.

*Crossing.* A_{v_1} and C_{v_1} share c_{v_1}; then C_{v_1} and B_{v_1} share d_{v_1}. Both are
still present. Now C_{v_1} is empty.

*B-round.* Consider the move from B_{v_j} to B_{v_{j+1}}. They share only f_{e_j}. The two
A-tiles that carry f_{e_j} lost it in the A-round. So from now on f_{e_j} can leave a B-tile
only at a move between B_{v_j} and B_{v_{j+1}} (a move A_w -> B_w cannot delete it, because
A_w no longer has it), and this is the first such move. So the move is standard and deletes
exactly f_{e_j}.

*Detour at w.* B_w and C_w share d_w, still present (C_w is untouched so far). C_w and A_w
share c_w, still present. For the move A_w -> B_w: by the A-round, A_w now holds a_w and the
f_e with e at w, e not in H. All of these are still on B_w, since B_w has so far only moved
along edges of H and to C_w. So the move is standard (a_w is common) and it deletes a_w and
all f_e with e at w, e not in H, from both tiles. The edge features of H that are still on
B_w are not on A_w, so they survive. After the detour A_w and C_w are empty and B_w holds
exactly the f_e with e in H at w that the B-round has not used yet.

*End.* The trail visits every vertex, so every w != v_1 gets its detour. When the B-round
ends, every f_e with e in H has been deleted from both B-tiles, so B_w is empty for
w != v_1, and the walk stands on B_{v_1} = {a_{v_1}} ∪ {f_e : e at v_1, e not in H}. These are
exactly the features left on A_{v_1}. The last move deletes them all. Every tile is empty. ∎

The walk has 2k + 3|V| moves; for a Hamiltonian cycle on n vertices that is 5n.

## 7. A worked example

G = triangle on vertices 1, 2, 3. I(G) has 9 tiles:

    A1 = {a1, c1, f12, f13}    B1 = {a1, d1, f12, f13}    C1 = {c1, d1}
    A2 = {a2, c2, f12, f23}    B2 = {a2, d2, f12, f23}    C2 = {c2, d2}
    A3 = {a3, c3, f13, f23}    B3 = {a3, d3, f13, f23}    C3 = {c3, d3}

The walk of Section 6.2 for the cycle 1, 2, 3 (15 moves; start on A1):

     1. A1 -> A2  deletes f12        6. B1 -> B2  deletes f12       11. B3 -> C3  deletes d3
     2. A2 -> A3  deletes f23        7. B2 -> C2  deletes d2        12. C3 -> A3  deletes c3
     3. A3 -> A1  deletes f13        8. C2 -> A2  deletes c2        13. A3 -> B3  deletes a3
     4. A1 -> C1  deletes c1         9. A2 -> B2  deletes a2        14. B3 -> B1  deletes f13
     5. C1 -> B1  deletes d1        10. B2 -> B3  deletes f23       15. B1 -> A1  deletes a1

If the edge 13 is removed (G = path 1 - 2 - 3, no Hamiltonian cycle), the 9-tile instance
has no teleport-free solution; exhaustive search confirms this.

## 8. Computer checks

All code is in `tiles/`; outputs are in `evidence/tiles/`. The exact solvers are:
`game.solve` (search over game states), `game.solve_plain` (same, no pruning),
`bruteforce.cpp` (the same search compiled; pruning level 2 uses reachability and dead-end
tiles only, level 3 adds a local parity rule explained in the file),
`satsolver.solve_sat` (SAT encoding of the game itself), and `static_solver` / `static_sat`
(search over partner structures, relying on Facts 1-3).

| Check | Script and output | Result |
|---|---|---|
| Rules engine and solvers on hand-checkable boards | `tiles/tests/smoke.py` | pass |
| The solvers against each other on random boards (3 to 8 tiles, sharing numbers 0 to 9): Python search with and without pruning and the two partner-structure solvers on every board, the SAT encoding of the game on every 20th | `solver_crosscheck.py 20000 11`, `solver_crosscheck_20000.txt` | 20,000 boards (16,931 solvable), 0 disagreements |
| Compiled search against the Python search, at all four pruning levels | `cbrute_crosscheck.py`, `cbrute_crosscheck.txt` | 1,200 boards, 0 disagreements |
| Theorem 3 on every connected graph with 2 to 5 vertices: Python search over game states against a brute-force test for a spanning closed trail; the walk of 6.2 replayed by the referee | `reduction_v2_all_graphs.py 5`, `reduction_v2_all_graphs_n5.txt` | 30 of 30 agree (14 solvable) |
| Theorem 3 on every connected graph with 2 to 6 vertices (142 graphs), compiled search | `reduction_v2_cbrute.py 900 small 3`, `reduction_v2_cbrute_upto6_level3.txt`; with weaker pruning `..._upto6.txt` | Level 3: 141 of 142 decided, 0 mismatches (73 solvable); 1 undecided after 15 CPU-minutes (K5 plus a pendant vertex, predicted not solvable). Level 2: 139 decided, 0 mismatches; 3 undecided (the same graph and two other dense graphs, predicted not solvable). A reviewer's solver decided every graph with 6 vertices, these included (Section 9) |
| Theorem 3 on every connected graph with 7 vertices and maximum degree 3 (64 graphs), compiled search with reachability and dead-end pruning only | `reduction_v2_cbrute.py 900 n7`, `reduction_v2_cbrute_n7_maxdeg3.txt` | 64 of 64 agree (13 Hamiltonian) |
| Cube and Wagner graph (Hamiltonian), Petersen graph and a 10-vertex cubic graph with a bridge (not Hamiltonian; 30 tiles each), compiled search | `reduction_v2_cbrute.py 1200 named [3]`, `reduction_v2_cbrute_named.txt`, `reduction_v2_cbrute_named_level3.txt` | Cube and Wagner graph: solvable, found by search. Petersen graph and bridged graph: `tiles/bruteforce.cpp` did not finish within 20 CPU-minutes per graph at either pruning level, so it makes no claim. The soundness reviewer's solver (search over game states with its own parity pruning and the symmetry that swaps A_v and B_v) exhausted both: not solvable. Re-run for this note, with the same state counts: Petersen 104,255,650, bridged graph 26,367,264 (`petersen_rerun_with_reviewer_solver.txt`) |
| Structural check of this construction and of the sharing-2 construction on 234 graphs (every connected graph with 3 to 7 vertices and maximum degree 3; 12 named cubic graphs; all connected cubic graphs on 8, 10, 12 vertices; two bridged cubic graphs): a SAT solver proves that no choice of partners passes the parity and connectivity conditions of Section 3 when G is not Hamiltonian; the explicit walk is replayed when it is | `both_reductions_structural.py 6000`, `both_reductions_structural.txt` | 142 Hamiltonian, 92 not, 0 mismatches |
| An earlier variant of the construction (4 tiles per vertex), connected graphs with 3 to 6 vertices and maximum degree 3, Python search | `reduction_small_graphs.py 6`, `reduction_small_graphs_n6.txt` | 47 graphs, 0 mismatches |

Two Python runs that were stopped by hand because they were too slow are kept as
`*_partial.txt`; every completed row in them agrees with the theorem.

## 9. Independent review

Five AI agents reviewed v0.1 of this note on 19 November 2026; four were told to find
errors, the fifth to find out whether the result is already known. Their reports and their
own programs are in `research/tiles/verification/` (and `research/tiles/novelty_check.md`).
The fixes they asked for are included in this version. Three more agents reviewed the
companion note (see there).

| Reviewer | Scope | Outcome |
|---|---|---|
| rules and basics (`referee_rules_and_basics.md`) | Sections 1-4 against the paper's text | No error. Ten points of the rules compared with the paper: all match. Own solver: Theorem 2 on 43,325 instances (two exhaustive families and a random one), the paper's sharing-number-1 theorem on 17,144, the paper's with-teleports theorem on 3,000, Facts 1-3 on 717 solutions: no failure |
| soundness (`referee_soundness.md`) | Section 6.1 | No error; four sentences needed half a line more. Own rules-only C solvers: 1,210 graphs decided, 0 disagreements, among them all graphs with 2 to 6 vertices (connected or not), all connected graphs with 8 vertices and maximum degree 3, and all 19 connected cubic graphs on 10 vertices (Petersen graph: 104,255,650 states, not solvable). 63 dense 7-vertex graphs hit its state limit |
| completeness (`referee_completeness.md`) | Section 6.2, parameters of Theorem 1 | No error. Hand simulation and 868 replayed cases, including closed trails that are not cycles |
| independent reimplementation (`independent/REPORT.md`) | everything, rebuilt from the paper and Section 5 without reading `tiles/` | No error. 134 graphs decided, 0 mismatches (8 dense 6-vertex graphs hit its state limit); 31,206 walks of 6.2 accepted; its solver agrees with `tiles/game.py` on 7,017 instances |
| novelty (`novelty_check.md`) | literature | No earlier solution found (arXiv, OpenAlex, Semantic Scholar, DataCite, Stack Exchange, Hacker News). DBLP and Google Scholar could not be queried |

Open items from the reviews: no human has read the proof; none of the reviewers read the
Garey-Johnson-Tarjan paper itself (the abstract in the Crossref record states the planar,
cubic, 3-connected case); the conference version of the FUN paper defers its Tiles proofs to
the full version; the definition in Section 1 was compared with the LaTeX source of the full
version by Claude while writing this note and by one reviewer of the companion note, not by
the reviewers listed above.

## 10. What this does and does not say

* It does not contradict the paper: with teleports allowed, or without teleports at sharing
  number 1, the problem is still linear-time.
* It says nothing about the puzzles the New York Times actually publishes; NP-completeness
  is a statement about worst-case families of instances.
* Novelty: a literature check on 19 November 2026 found no earlier solution
  (`research/tiles/novelty_check.md`). It could not search everything; the authors of the
  paper have not been asked.

## References

* A. G. Alberti, F. Chierichetti, M. Giacchini, D. Muscillo, A. Panconesi, E. Tani. Man, These
  New York Times Games Are Hard! A Computational Perspective. 13th International Conference
  on Fun with Algorithms (FUN 2026), LIPIcs volume 366, pages 2:1-2:23, 2026.
  doi:10.4230/LIPIcs.FUN.2026.2. Full version: arXiv:2509.10846.
* M. R. Garey, D. S. Johnson, R. E. Tarjan. The planar Hamiltonian circuit problem is
  NP-complete. SIAM Journal on Computing 5(4):704-714, 1976. doi:10.1137/0205049.
* W. R. Pulleyblank. A note on graphs spanned by Eulerian graphs. Journal of Graph Theory
  3(3):309-310, 1979. doi:10.1002/jgt.3190030316.

(Bibliographic records retrieved from DataCite and Crossref on 19 November 2026; see
`research/tiles/novelty_check.md`. Verify against the publisher pages before external use.)
