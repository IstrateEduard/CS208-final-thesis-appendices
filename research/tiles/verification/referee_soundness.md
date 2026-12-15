# Referee report: soundness direction (Section 6.1) of "Teleport-free Tiles is NP-complete"

Reviewed file: research/tiles/tiles_np_complete.md (draft v0.1, 19 Nov 2026). Lens: Section 6.1 only
("a solution gives a spanning closed trail"), plus Sections 3 and 5 as far as 6.1 depends on them.
Status of this report: final. All runs quoted below have finished.

## 1. Verdict

Section 6.1 is correct. Every sentence was re-derived by hand (Section 3); none is false. Three sentences are true
but lean on an unstated half-line (Section 5, items W1-W3). No counterexample exists among the 1,210 distinct
graphs decided by exhaustive rules-only search (Section 4): all 590 of them that have no spanning closed trail are
unsolvable, including the Petersen graph and the 10-vertex cubic graph with a bridge. 63 dense 7-vertex graphs
without a spanning closed trail were NOT decided by rules-only search (state limit); they are listed as unresolved
in Section 6.

## 2. Section 5 (construction), re-derived

Feature incidence, from the definitions A_v = {a_v, c_v} + F_v, B_v = {a_v, d_v} + F_v, C_v = {c_v, d_v},
F_v = {f_e : e at v}:

| feature | tiles carrying it | count |
|---|---|---|
| a_v | A_v, B_v | 2 |
| c_v | A_v, C_v | 2 |
| d_v | B_v, C_v | 2 |
| f_uv | A_u, B_u, A_v, B_v | 4 |

Intersections: A_v ∩ B_v = {a_v} + F_v; A_v ∩ C_v = {c_v}; B_v ∩ C_v = {d_v}. For u != v: F_u ∩ F_v = {f_uv} if uv
is an edge (G simple, so at most one such edge), else empty; the letters a, c, d of u do not occur on tiles of v;
hence X ∩ Y = F_u ∩ F_v for X in {A_u, B_u}, Y in {A_v, B_v}, and C_u ∩ (any tile of v) is empty.
All as stated in the note. Machine check: for every graph with at most 5 vertices my own builder
(soundness/slib.py) and tiles/reduction_v2.py give the same matrix of intersection sizes.
Counts: 3|V| tiles; size = sum over v of (2 + deg v) + (2 + deg v) + 2 = 6|V| + 4|E|. Cubic G: tiles of size 5 or 2,
sharing number |A_v ∩ B_v| = 4, features on 2 or 4 tiles, no two tiles equal. Correct.

## 3. Section 6.1 sentence by sentence

Prerequisites from Section 3 (checked because 6.1 rests on them):

- Fact 1 (a pair of tiles is used at most once): proved. A move deletes all common live features, deletion is permanent.
- "the solution is a trail in P that uses every edge of P exactly once", parity and connectivity bullets: proved.
  A walk that traverses every edge of a graph exactly once has all degrees even if it is closed, and exactly its two
  ends odd otherwise. A walk that starts and ends on the same tile is the closed case (0 odd tiles), covered by
  "at most two".
- Fact 2 (partner map p_f is a fixed-point-free involution on N(f)): proved.
- Fact 3 (neighbours of X in P = {p_f(X) : f in X}): proved.

Section 6.1:

| # | Sentence (quoted) | Status |
|---|---|---|
| 1 | "p_{a_v}(A_v) = B_v, p_{c_v}(A_v) = C_v, p_{d_v}(B_v) = C_v. So A_vB_v, A_vC_v and B_vC_v are edges of P" | proved (each of these features is on exactly two tiles) |
| 2 | "p_{f_e} pairs these four tiles up, so exactly one of the following holds: (idle) ... (active) ..." | proved; true but worth one extra sentence: a 4-set has exactly three perfect matchings, {A_uB_u, A_vB_v}, {A_uA_v, B_uB_v}, {A_uB_v, B_uA_v}; the first is "idle", the other two are "active" |
| 3 | "Let H be the set of active edges and s_v the number of active edges at v." | fine; "active" is a property of the edge, the same seen from u and from v, by #2 |
| 4 | "the neighbours of A_v in P are: B_v ..., C_v ..., and one tile of {A_u, B_u} for each active edge vu. These are 2 + s_v different tiles, because different active edges at v lead to different vertices u." | proved; uses that G is simple (no parallel edges, no loops) and u != v so the tiles of u differ from B_v, C_v |
| 5 | "The same count holds for B_v. And C_v has exactly the two neighbours A_v and B_v." | proved |
| 6 | "At most two tiles have odd degree in P. If s_v were odd ... contradiction. Hence every s_v is even." | proved. Covers closed walks and walks that start and end on the same tile (then zero odd tiles) |
| 7 | "The only edges of P between tiles of different vertices u, v are the two edges created by an active edge uv." | true, needs one sentence: an edge of P joins X and p_f(X), which both contain f; by Section 5 tiles of different vertices have only f_uv in common, and C-tiles nothing |
| 8 | "P is connected and contains all 3\|V\| tiles (none is empty)." | proved (Section 3 connectivity bullet; every tile of I(G) has at least 2 features, also for isolated vertices) |
| 9 | "Therefore the graph (V, H) is connected" | true, needs one sentence: contract {A_v, B_v, C_v} to v; a path in P maps to a walk in (V, H) by #7 |
| 10 | "since \|V\| >= 2 this also gives s_v >= 1, hence s_v >= 2" | proved |
| 11 | "By Euler's theorem it has an Eulerian circuit, which is a spanning closed trail of G." | proved (connected, all degrees even and positive) |
| 12 | "If G has maximum degree at most 3 then s_v = 2 for every v, so H is a connected 2-regular spanning subgraph: a Hamiltonian cycle." | proved (s_v even, 2 <= s_v <= 3) |

Answers to the specific questions of the brief:

(a) Idle/active dichotomy. Complete. The scenario "f_e deleted from A_u and B_u at the move A_u-B_u while A_v
    and B_v delete it with tiles of u" is impossible: a move deletes f_e only from two tiles on which it is live at
    that moment (Fact 2), so after A_u-B_u the only tiles still carrying f_e are A_v, B_v, and each can only lose it
    in the move A_v-B_v. Formally p is an involution, so p(A_u) = B_u forces p(B_u) = A_u and p(A_v) = B_v.
(b) deg_P(A_v) = deg_P(B_v) = 2 + s_v. Correct for simple G. P is a simple graph by Fact 1 (a pair is never used
    twice), so no multigraph issue arises inside P. The statement would be FALSE for multigraphs (two parallel
    active edges to the same neighbour give the same partner tile) and for loops; the note restricts to simple
    graphs in Theorem 3 and Section 5, and tiles/reduction_v2.py asserts it. No gap.
(c) Parity. Correct, including closed walks. If the walk is closed there are 0 odd tiles and the argument is the
    same (s_v odd would give 2 odd tiles: contradiction at once).
(d) Connectivity, s_v = 0. Correct. s_v = 0 would leave {A_v, B_v, C_v} without an edge of P to the other
    3(|V|-1) >= 3 non-empty tiles, contradicting connectivity of P.
(e) Small cases. |V| = 2: G is K_2 or 2K_1, s_v <= 1 < 2, so I(G) is unsolvable; neither graph has a closed trail
    through both vertices. |V| = 3: only the triangle has a spanning closed trail. Isolated or degree-1 vertex:
    s_v <= 1, unsolvable. Disconnected G: (V, H) cannot be connected, unsolvable. All confirmed by exhaustive
    search (Section 4). |V| = 1 is excluded by the theorem (I(K_1) is solvable: A, B, C, A).
(f) Max degree <= 3. Correct in both directions: an even connected spanning subgraph with all degrees in {2} is a
    single cycle through all vertices; conversely a Hamiltonian cycle is a spanning closed trail.

## 4. Counterexample search

Goal: a graph G with no spanning closed trail whose I(G) is solvable without teleports. None found.

### 4.1 Solvers used

All in research/tiles/verification/soundness/.

| Solver | What it is | Assumptions beyond the rules |
|---|---|---|
| tsolve.c mode 0 | memoised DFS over (current tile, board); nothing else | none |
| tsolve.c mode 1 | + connectivity and dead-end pruning (same two rules as tiles/game.py) | none (rules proved in the source comment) |
| tsolve2.c mode 2 | + forced-pair parity pruning | none (proof in the source comment) |
| tsolve5.c | mode 2 + symmetry reduction A_v <-> B_v, c_v <-> d_v | the swap is an automorphism of I(G); verified by the program on every input |
| matchenum.c ("tier 2") | enumerates all 3^m partner matchings, builds P, tests "connected, <= 2 odd tiles" | Facts 1-3 of the note. This only re-checks the COUNTING of 6.1, it is not a rules-level test |

Is tiles/game.py `solve` exact? Read it: yes. It memoises dead states on (current tile, full board), on which the
future depends completely; pruning (1) and (2) are obviously sound; pruning (3) is sound because a non-current
tile with exactly one live neighbour N can only be entered from N, once, and cannot be left. I did not rely on it:
all results below come from my own solvers, and tiles/game.py was only used as a cross-check on graphs with <= 4
vertices (agreement on all 18).

Cross-checks of my solvers against tsolve mode 0 (no pruning): all 51 graphs with 2..5 vertices, every mode of
every solver, same answer; tsolve5 against tsolve2 (no symmetry) on the 153 six-vertex graphs both decided, same
answer; 1500 + 500 random generic Tiles instances (not from the reduction; about 20%
unsolvable), pruning modes 1, 2, same answer. Every winning walk returned by any solver is replayed by my own
Python referee (slib.referee).

### 4.2 Rules-only exhaustive search: graphs tested and outcomes

"agree" = (I(G) solvable) equals (G has a spanning closed trail, by brute force over edge subsets).

| Family | Graphs | Decided | Solvable | Unsolvable | Disagreements | Undecided (state limit) | Output file (soundness/out/) |
|---|---|---|---|---|---|---|---|
| ALL graphs, 2..5 vertices, connected and disconnected, NO pruning | 51 | 51 | 14 | 37 | 0 | 0 | all_n2to5_noprune.txt |
| ALL graphs, 6 vertices, connected and disconnected (tsolve2, no symmetry) | 156 | 153 | 59 | 94 | 0 | 3 | all_n6_prune2.txt |
| same 156 graphs, tsolve5 (atlas #191 = K5 + pendant vertex needed a second run with a 185M limit: unsolvable, 119,743,509 states) | 156 | 156 | 59 | 97 | 0 | 0 | all_n6_sym_prune2.txt, atlas191_K5_pendant.txt |
| connected, 7 vertices, max degree <= 3 (all 64) | 64 | 64 | 13 | 51 | 0 | 0 | conn_n7_maxdeg3_sym_prune2.txt |
| connected, 7 vertices, <= 10 edges (all 350; contains the 64 above) | 350 | 350 | 89 | 261 | 0 | 0 | conn_n7_mle10_sym_prune2.txt |
| connected, 7 vertices, >= 11 edges (all 503) | 503 | 437 | 401 | 36 | 0 | 63 without trail + 3 with trail | conn_n7_mge11_sym_prune2.txt, conn_n7_mge11_leftover.txt |
| connected, 8 vertices, max degree <= 3 (all 194, incl. the 5 cubic ones) | 194 | 194 | 38 | 156 | 0 | 0 | conn_n8_maxdeg3_sym_prune2.txt |
| all 19 connected cubic graphs on 10 vertices | 19 | 19 | 17 | 2 | 0 | 0 | named_sym_prune2.txt |
| named: Petersen, cubic-10 with bridge, Petersen minus a vertex, K3,3, prism, theta(2,2,2), theta(3,3,3), two K4-e joined | 8 | 8 | 4 | 4 | 0 | 0 | named_sym_prune2.txt |

Distinct graphs decided by rules-only search (rows 1, 3, 5, 6, 7, 8 are disjoint; of the 8 named graphs only
Petersen-minus-a-vertex, theta(3,3,3) and "two K4-e joined" are new): 51 + 156 + 350 + 437 + 194 + 19 + 3 = 1,210.
Of these, 590 have no spanning closed trail and ALL 590 are unsolvable; 620 have one and all 620 are solvable.
Zero disagreements.

Graphs the brief asked for by name:
- Trees: every tree on 2..7 vertices, and the 11 trees on 8 vertices with max degree <= 3 (8-vertex trees with a
  vertex of degree >= 4 were not run). All unsolvable.
- Graphs with bridges / a cut vertex: all of them up to 6 vertices, all with 7 vertices and <= 10 edges, all subcubic
  ones on 8 vertices; plus "two triangles joined by a bridge" (unsolvable), bowtie = two triangles sharing a cut
  vertex (solvable, it has a spanning closed trail but no Hamiltonian cycle), cubic-10 with a bridge (unsolvable,
  26,367,264 states).
- K_{2,3}: unsolvable (3,083,343 states with no pruning at all; 30,824 with tsolve5).
- The two cubic graphs on 6 vertices, K_{3,3} and the prism: both solvable, as they should be (both Hamiltonian).
- Petersen graph (cubic, 2-connected, no Hamiltonian cycle; 30 tiles): UNSOLVABLE, 104,255,650 states explored.
  This is the most relevant single test: a counterexample to soundness on a cubic graph would have to look like this.
- 7-vertex max-degree-3 graphs: all 64 connected ones, 0 disagreements.
- Disconnected graphs and graphs with isolated vertices: all with <= 6 vertices; all unsolvable, including
  "triangle + isolated vertex" and "two disjoint triangles".
- |V| = 2: both graphs unsolvable. |V| = 3: only the triangle is solvable.

### 4.3 Claims of 6.1 tested on actual winning walks

- On every winning walk found in 4.2 (one per solvable graph, 620 walks) the script recomputes P and the partner
  maps from the walk and asserts: Fact 1, Fact 3, forced edges, the idle/active dichotomy, deg_P(A_v) = deg_P(B_v)
  = 2 + s_v, deg_P(C_v) = 2, s_v even and >= 2, (V, H) connected. No assertion failed (slib.check_61_claims).
- ALL winning walks, not just one: C3 (10,656 walks), C4 (96,768), K4 minus an edge (96,768), K4 (290,304), and the
  first 300,000 of C5 and of the bowtie. Every claim holds on every walk (all_walks.py).
  Side observation: every winning walk is CLOSED (starts and ends on the same tile) and has exactly 3|V| + 2|H|
  moves. This follows from 6.1 (all degrees 2 + s_v and 2 are even), and the note could say so.

### 4.4 Tier 2: the counting step on all 3^m matchings

For each graph, every assignment of one of the three perfect matchings to every edge feature; P built explicitly;
test "P connected with at most two odd tiles"; if it passes, H must be connected, spanning, even, min degree 2.
1,019 graphs (all atlas graphs with <= 7 vertices and <= 12 edges, plus Petersen, cube, Wagner graph, K3,3, prism,
K3,4, K2,4, K2,5, K5, cubic-10 with bridge; and separately the 63 undecided graphs of Section 6): 0 violations, and "some matching passes" coincides with "G has a
spanning closed trail" on all 1,019 (out/tier2.txt). Petersen: 14,348,907 matchings, none passes.

## 5. Issues

None is an error in the mathematics of 6.1.

- W1 (wording, 6.1 "Edge features"). "p_{f_e} pairs these four tiles up, so exactly one of the following holds".
  Add: "a set of four tiles has exactly three perfect matchings: {A_uB_u, A_vB_v} (idle) and {A_uA_v, B_uB_v},
  {A_uB_v, B_uA_v} (active)". This also answers the natural worry "f_e deleted at A_u-B_u but A_v, B_v delete it
  with tiles of u": impossible, p is an involution.
- W2 (wording, 6.1 "Connectivity"). "The only edges of P between tiles of different vertices u, v are the two edges
  created by an active edge uv." Add the reason: an edge of P joins X and p_f(X), which share f, and by Section 5
  tiles of different vertices share only f_uv.
- W3 (wording, 6.1 "Connectivity"). "Therefore the graph (V, H) is connected". Add: "contract {A_v, B_v, C_v} to v".
- W4 (wording, 6.1 "Degrees"). "because different active edges at v lead to different vertices u": say "because G
  is simple". The degree formula is false for multigraphs and loops; the note never claims it there.
- M1 (minor, Section 7, outside 6.1). The table rows "Same, 6 vertices (112 more graphs) ... see evidence/tiles/" and
  "Same, max degree 3, up to 7 vertices ... see evidence/tiles/" pointed to runs that were still in progress when I
  read them (01:27: no summary line, the n=7 file contained no 7-vertex graph; later renamed *_partial.txt). The table
  should state the real coverage. My runs in 4.2 can be cited instead.
- Optional strengthening: state the corollary "every solution of I(G) is a closed walk with 3|V| + 2|H| moves".

## 6. Unresolved (not verified by me at the level of the rules)

- 63 connected 7-vertex graphs with 11..16 edges and NO spanning closed trail were not decided by rules-only
  search (20M-state limit each; listed with LIMIT in out/conn_n7_mge11_sym_prune2.txt, plus atlas #1213 in
  out/conn_n7_mge11_leftover.txt). For these, unsolvability rests on the hand proof and on tier 2 only: for all 63,
  none of the 3^m partner matchings gives a connected P with at most two odd tiles (out/tier2_undecided_n7.txt).
  A larger state limit would probably settle them (the 6-vertex graph K5 + pendant needed 120M states).
- 3 dense 7-vertex graphs WITH a spanning closed trail (atlas #1206, #1234, #1252 = K7) were not solved by search
  (limit / instance too large for my 128-bit key). Not relevant to soundness; solvable confirmed by replaying the
  explicit walk of 6.2 with my referee.
- No 9-vertex family and no graph with more than 11 vertices was tested.
- I did not referee Section 6.2, Theorem 2, the NP-membership bound or the citation of Garey-Johnson-Tarjan beyond
  reading them; they are outside this lens.

## 7. Files

All under research/tiles/verification/soundness/: solvers tsolve.c, tsolve2.c, tsolve5.c, matchenum.c (tsolve3.c and
tsolve4.c are two extra pruning/canonicalisation experiments that gave no speed-up; no result above depends on them);
slib.py (own instance builder, referee, closed-trail test, 6.1 claim checker); drivers run_atlas.py, run_list.py,
run_tier2.py, tier2_undecided.py, all_walks.py, gen8.py; cross-checks t_smoke.py, t_prune2.py, t_canon.py, t_sym.py;
raw outputs in out/. Nothing under tiles/ or the note itself was modified.
