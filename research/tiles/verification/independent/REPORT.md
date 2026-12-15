# Independent reimplementation check of "Teleport-free Tiles is NP-complete"

Date: 19 November 2026. Status: FINISHED. Lens: independent reimplementation.

Verdict: **no error found.** My own rules engine, solver, instance builder and graph tests
reproduce Theorem 3 of the note on every graph I could decide, and my solver agrees with
`tiles.game.solve` on every random instance. Unresolved items are listed at the end.

Independence: nothing under `tiles/` was read. The rules were taken from the paper text
(`references/papers/FUN2026.2_nyt_games.txt`, paragraph "Tiles." and Section 5), the
construction from Section 5 of the note. `tiles.game.Instance` / `tiles.game.solve` were only
called as a black box in step 4.

## What was built (all in this folder)

| File | Content |
|---|---|
| `tiles_indep.py` | instance; referee `replay` (works on sets); `solve_plain` (DFS over states (current tile, live features), memo of dead states, no pruning); `solve` (same + 3 sound prunings: feature parity, reachability, at most one pendant tile); `solve2` (adds a forced-degree parity pruning) |
| `csolve.c`, `csolve_py.py` | C port of `solve` for the 6-vertex graphs. Memo stores full states (no hashing shortcuts). Every YES walk is replayed by the Python referee |
| `sat_indep.py` | a structurally different decision procedure: time-indexed SAT encoding of the rules (horizon size/2) |
| `reduction_indep.py` | builder for I(G); spanning closed trail test by edge subsets (connected, spanning, all degrees even) and, separately, by DFS over trails; Hamiltonian cycle by permutations; the explicit walk of Section 6.2 |
| `run_graphs.py`, `run_graphs_c.py` | step 3 drivers, output `results.txt` |
| `selfcheck.py`, `sat_check.py`, `misc_checks.py` | internal checks, logs `selfcheck.log`, `misc_checks.log` |
| `crosscheck.py`, `crosscheck2.py`, `randinst.py` | step 4, output `crosscheck_results.txt` |

## Internal validation of my own solvers

- `solve_plain`, `solve`, `solve2`: 4000 random even-parity instances + 1000 unrestricted ones, 0 disagreements.
- C port vs `solve`: 3000 random instances and the 30 graphs with 2 to 5 vertices: same answer, same walk, **same number of visited states** in every case.
- SAT encoding vs `solve_plain`: 300 random instances, 0 disagreements (too slow on unsolvable I(G) to be used further).
- Paper Theorem 24 (sharing number 1, Eulerian trail of the structure graph between tile vertices) vs `solve_plain`: 3000 random sharing-1 instances, 0 mismatches. This supports that my reading of the rules is the paper's.

## Step 3: Theorem 3 on small graphs (`results.txt`)

| Graphs | Count | Solver = spanning closed trail | Mismatch | Undecided |
|---|---|---|---|---|
| connected, 2 to 5 vertices (all) | 30 | 30 | 0 | 0 |
| connected, 6 vertices, max degree <= 3 (all) | 29 | 29 | 0 | 0 |
| connected, 6 vertices, max degree >= 4 | 83 | 75 | 0 | 8 |

- 134 graphs decided, 0 mismatches. Solvable 73, unsolvable 61.
- The 8 undecided graphs (atlas G156, G157, G158, G159, G160, G177, G178, G191; 9 to 11 edges, max degree 4 or 5) hit the limit of 35,000,000 states. All 8 have no spanning closed trail, so the note predicts "unsolvable"; my solver neither confirmed nor refuted this. A retry with 150,000,000 states was stopped (memory).
- The cases that separate "spanning closed trail" from "Hamiltonian cycle" are covered: e.g. G42 and G46 (5 vertices, max degree 4) have a spanning closed trail, no Hamiltonian cycle, and I(G) is solvable.
- For max degree <= 3 (2 to 6 vertices, 48 graphs) spanning closed trail = Hamiltonian cycle in every case.
- The two spanning-closed-trail tests agree on all 142 graphs.
- Explicit walk of Section 6.2: for every connected spanning even subgraph H of every graph, one Eulerian circuit, every start vertex, both directions: 31,206 walks built from the note's text, 31,206 accepted by my referee.
- Every YES answer of my solver is a walk accepted by my referee.

## Step 4: my solver vs `tiles.game.solve` (`crosscheck_results.txt`)

| Batch | Instances | Solvable | Yes/no disagreements |
|---|---|---|---|
| random, 3-7 tiles, 2-8 features, even parity, sharing number 1 to 8, 2029 with two equal tiles | 4000 | 3443 | 0 |
| sparse random (features on 2, 4 or 6 tiles), 1158 with two equal tiles | 3000 | 2463 | 0 |
| I(G) from my builder, graphs with 2-4 vertices and 5-vertex graphs with <= 5 edges | 17 | - | 0 |

Total 7017 instances, 0 disagreements. Every walk returned by `tiles.game.solve` was accepted by my referee.

## Statement-level checks (`misc_checks.log`)

- Section 5 / Theorem 1 parameters for cubic G (K4, K3,3, prism, cube, Petersen): 3|V| tiles, size 6|V|+4|E|, every feature on 2 or 4 tiles, tiles of size 2 or 5, sharing number 4, no equal tiles. Correct.
- "For a Hamiltonian cycle the walk has exactly 5n moves": correct on C5, K4, cube.
- Section 4 remark, example X={a1,a2,b1,b2,c1,c2},{a1,a2},{b1,b2},{c1,c2}: structure graph Eulerian, not solvable. Correct. "Or the other way round": correct, e.g. {p,q1,q2},{p,r1,r2},{s,r1,r2},{s,q1,q2} is solvable (walk 0,1,2,3,0) while all four tile vertices have odd degree in the structure graph.
- Note Theorem 2 (every feature on exactly two tiles: solvable iff the share graph on non-empty tiles has an Eulerian trail): 3000 random instances, 0 mismatches.
- Section 7 counts: 30 connected graphs with 2-5 vertices, 112 with 6 vertices. Correct.

## Reading of the proof

I read Sections 3 to 6 line by line and found no gap. Points I specifically tried to break:
- 6.1 "These are 2 + s_v different tiles": needs G simple. Stated.
- 6.1 parity step (at most two odd tiles, A_v and B_v have equal degree, sum of s_w even): sound.
- 6.2 detour "All of these are still on B_w": holds because no move of the walk joins tiles of two vertices along a non-trail edge.
- 6.2 vertices visited several times by the trail (degree 4 in H), including v_1 in mid-round: no detour is inserted, B-tile is still non-empty. Covered by the replayed walks on graphs with max degree >= 4.

## Unresolved (not verified by me)

1. 8 six-vertex graphs with max degree >= 4 were not decided by my solver (see above). They are outside the max-degree-3 range the task asked for.
2. Exhaustive evidence stops at 6 vertices. Theorem 1 for general cubic graphs rests on the written proof, which I checked by reading only, not formally.
3. The Garey-Johnson-Tarjan 1976 reference and the arXiv/DOI identifiers were not checked against the publisher record in this session.
4. The "see evidence/tiles/" rows of the note's Section 7 table were not inspected (outside this lens).

## Consequence for the project goal

If the note is right, teleport-free Tiles has a polynomial-time algorithm only if P = NP. The polynomial-time result that does hold is the paper's Theorem 4 (with teleports allowed: linear time) and Theorem 24 / the note's Theorem 2 (restricted teleport-free cases).
