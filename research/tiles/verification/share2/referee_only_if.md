# Referee report: "only if" direction of Theorem 5 (tiles_sharing2.md, Sections 1-3)

Date: 19 November 2026. Reviewer: AI referee (lens: a teleport-free solution of J(G) forces a
Hamiltonian cycle). Status: FINAL for this lens. Not a human expert check.

## Verdict

**The "only if" direction is correct.** I found no error in Section 1 (gadget, table),
Section 2 (states, Lemma 1) or Section 3 (Lemma 2, proof of "only if"), and no counterexample
in 246 graph runs (173 non-Hamiltonian). Only wording-level remarks (list at the end).
What I did NOT verify is listed in "Unresolved / not verified".

Scope: I did not referee Section 4 ("if" direction, Lemmas 3-4), NP membership, or the paper
comparison. Facts 1-3 of tiles_np_complete.md are relied on; I re-derived them by hand and found
no problem (see Check 5 for an empirical cross-check).

All code is my own and is in this folder; nothing under tiles/ or the notes was edited.

| file | purpose |
|---|---|
| `my_gadget.py` | own builder of J(G) from the text of Section 1 (no import from tiles/) |
| `check1_table.py` | table of common features, sharing number, multiplicities, tile sizes |
| `check2_lemma1.py` | Lemma 1, exhaustive for one gadget (46 656 configurations) |
| `check2b_whole_instance.py` | Lemma 1, parity identity of Lemma 2, inter-gadget pairs, on whole J(G), random states |
| `check3_oddsets.py` | all achievable sets of odd tiles of a gadget (support for Lemma 2) |
| `my_search.py`, `check4_search.py` | own counterexample search (SAT method A, non-SAT method B), comparison with `tiles.static_sat.static_feasible` (C) |
| `check5_facts_crosscheck.py` | Facts 1-3 as a necessary condition vs own real-rules brute force, random instances |
| `check6_realrules_K2.py` | real-rules brute force on J(K2) (did not finish, see Unresolved) |
| `out_check4_*.txt` | raw output of Check 4, one row per graph |

## Check 1 - gadget and table of Section 1: confirmed

For every pair of tiles of J(G) the set of common features was compared with the table "Pairs
of tiles with a common feature" (coded row by row, "nothing else" included), on 15 graphs:
K1, K2, P3, K3, claw, C4, K2,3, P6, two disjoint triangles, and the cubic K4, K3,3, prism, cube,
Petersen, dodecahedron; each with the note's port numbering and with two random injective port
numberings (more general than the note).

Result: 0 mismatching pairs in all 45 instances. Sharing number 2. Feature multiplicities
exactly {2, 4}. Sizes: Z 2, U/W 4, P/Q 6 (+1 if the port is used), so at most 7. All tiles
are distinct as sets. The instance built by `tiles/reduction_share2.build` is the same as mine
(same carrier set for every feature) on all 246 graphs of Check 4.

## Check 2 - Section 2 and Lemma 1: confirmed

**States.** A link is on 4 tiles; 4 tiles have exactly 3 perfect matchings. The three states
listed for al_ij, be_ij and x_e are exactly these three matchings (checked by program: every
matching of every link is classified as exactly one of ride / a / b, resp. ride / P-P,Q-Q /
P-Q,Q-P). So "each link is in exactly one of three states" is complete.

**Lemma 1 by hand.** Partners of each tile (private partners first, then per link: ride / a / b):

| tile | private partners | link 1 | link 2 | external |
|---|---|---|---|---|
| P_1 | Q_1, Z_1, U_12, U_13 | al_12: U_12 / W_12 / Q_2 | al_13: U_13 / W_13 / Q_3 | Q_1 or other gadget |
| P_2 | Q_2, Z_2, U_12, U_23 | be_12: U_12 / W_12 / Q_1 | al_23: U_23 / W_23 / Q_3 | Q_2 or other gadget |
| P_3 | Q_3, Z_3, U_13, U_23 | be_13: U_13 / W_13 / Q_1 | be_23: U_23 / W_23 / Q_2 | Q_3 or other gadget |
| Q_1 | P_1, Z_1, W_12, W_13 | be_12: W_12 / U_12 / P_2 | be_13: W_13 / U_13 / P_3 | P_1 or other gadget |
| Q_2 | P_2, Z_2, W_12, W_23 | al_12: W_12 / U_12 / P_1 | be_23: W_23 / U_23 / P_3 | P_2 or other gadget |
| Q_3 | P_3, Z_3, W_13, W_23 | al_13: W_13 / U_13 / P_1 | al_23: W_23 / U_23 / P_2 | P_3 or other gadget |
| U_ij | P_i, P_j | al_ij: P_i / Q_j / W_ij | be_ij: P_j / Q_i / W_ij | - |
| W_ij | Q_i, Q_j | al_ij: Q_j / P_i / U_ij | be_ij: Q_i / P_j / U_ij | - |
| Z_k | P_k, Q_k | - | - | - |

In every row the non-ride partners are new tiles, pairwise different, except U_ij/W_ij when both
links are in state b. This gives the nine formulas of Lemma 1 exactly as stated; each of
A_12, A_13, A_23, B_12, B_13, B_23 occurs once among the P formulas and once among the Q formulas.

**Lemma 1 by program.** `check2_lemma1.py`: for each of the 8 sets of used ports, all 3^6 states
of the six internal links times all 3^d states of the d external links (external links are real:
the gadget is the centre of a star, built by my builder): 729 * (1 + 3*3 + 3*9 + 27) = 46 656
configurations, 15 tiles each. Degree = number of distinct partners, computed from the definition.
**0 mismatches with the formulas.** The only coincidences of partners that ever occur are:
a riding link with the private feature of its host pair (P-U, U-P, Q-W, W-Q, and P_k-Q_k for a
riding x_e), and U_ij-W_ij for al_ij, be_ij both in state b. No other coincidence exists, as the
proof says. `check2b_whole_instance.py`: 30 450 random full assignments on K2, P3, K3, claw,
K2,3, K4, K3,3, Petersen, dodecahedron (all gadgets random, both port numberings):
0 violations of the formulas, of "pairs between two gadgets = pairs of active external links",
and of s_v = o_P + mu = o_Q + mu (mod 2).

## Check 3 - Lemma 2 and the proof of "only if": confirmed line by line

* Sum of the three P formulas mod 2: 12 + s_v + (A_12+A_13+B_12+A_23+B_13+B_23) = s_v + sum(A+B). OK.
  Sum of the three U formulas: 6 + sum(A+B) - mu. OK. Hence s_v = o_P + mu; same for Q/W. OK.
* Merged case: U_ij, W_ij of degree 3 are two odd tiles, hence the only ones; a second merged
  pair anywhere would give two more odd tiles, so mu = 1 at this vertex and 0 elsewhere. OK
  (the note skips this half sentence, see remark W1).
* Non-merged case: s_v odd forces one odd tile on the P/U side and one on the Q/W side of the
  SAME gadget; so two odd tiles in two different gadgets are impossible, and an odd s_v uses up
  both odd tiles; the handshake argument sum s_w = 2|H| then gives the contradiction. OK.
* Attack "the walk may start and end anywhere": covered, the proof only uses "at most two odd
  tiles" and never where they are. By program (`check3_oddsets.py`, exhaustive): the achievable
  sets of odd tiles of a gadget always have even size, never contain a Z tile (deg Z = 2 always),
  and the sets with at most 2 tiles are exactly: {} and {U_ij, W_ij} when s_v is even;
  {P_k, Q_k} (k = 1, 2, 3) when s_v is odd. So an odd s_v always costs 2 odd tiles in that gadget,
  and the number of vertices of odd s_v is even: at least 4 odd tiles. A Hamiltonian PATH, the
  natural near miss, gives exactly 4 odd tiles (minodd = 4 for paths in Check 4).
* Unused ports (degree < 3): X_k = 0, and Lemma 1 was checked for all 8 used-port sets. OK.
* Pairs between different gadgets: the only common feature is x_e (table, checked), a standard
  move deletes at least one feature, so it deletes x_e and the two tiles are partners for x_e. OK.
* "(V, H) connected": contract each gadget in the connected graph P. OK. s_v >= 1 needs |V| >= 2. OK.
* s_v even, >= 1, <= 3 gives s_v = 2; a connected 2-regular spanning subgraph of a simple graph is
  a Hamiltonian cycle (this is where "simple" and, implicitly, |V| >= 3 enter). OK.
* |V| = 3: P3 infeasible, K3 feasible. Disconnected G, vertices of degree 0 or 1: infeasible
  (Check 4). |V| = 2 (K2): infeasible, consistent with the proof (needs only |V| >= 2).
  |V| = 1: J(K1) IS statically feasible (all links ride), so the hypothesis "at least 3 vertices"
  (at least 2 would do) cannot be dropped; the theorem states it, so this is not an error.

## Check 4 - search for a counterexample: none found

Own search, two independent methods, both independent of tiles/static_sat.py:

* A: generic SAT (Glucose4; own encoding: one-hot matching per feature, pair variables, XOR chain
  per tile, own sequential counter "at most 2 odd", lazy connectivity cuts). Knows nothing about
  the gadget or about Lemmas 1-2.
* B: no SAT. Per gadget, exhaustive table (3^6 internal states, degrees from the definition) of
  achievable odd-tile sets for each X in {0,1}^3; then all 2^|E| edge subsets H, connected
  spanning ones only, minimum total number of odd tiles ("minodd"). Run when |E| <= 20.
* C: `tiles.static_sat.static_feasible` on the instance of `tiles/reduction_share2.build`.
* ham: own brute-force enumeration of all Hamiltonian cycles.
* For Hamiltonian graphs the SAT witness's set H of active edges was checked to be a Hamiltonian
  cycle; for the small graphs ("Hset") ALL sets H occurring in static solutions were enumerated
  and equal the set of all Hamiltonian cycles of G (e.g. K4: 3, K3,3: 6, cube: 6, Petersen: 0).
* Groups "small" and "named" (up to 12 vertices) were also run with two random port numberings.

Graphs tested (every row is in `out_check4_*.txt`):

* small (41 + K1): K1; 2 and 3 isolated vertices; K2; K2 + isolated; P3; K3; K3 + isolated;
  K3 + K3; K4 + K4; C4 + K2; paths P4, P5, P7; claw; spiders (1,1,2), (2,2,2); binary tree on 7
  vertices; caterpillar; C4, C5, C7; paw; C4 + pendant; two triangles + bridge; two C4 + bridge;
  two triangles joined by a path; K2,3; theta(1,2,2), theta(2,2,2), theta(0,1,1), theta(0,2,3),
  theta(1,1,3); K4; K4 with a subdivided edge; a 6-vertex graph 0-{1,2,3}, 1-4, 2-4, 3-5-4;
  ladder L4; ladder L3 + pendant; K3,3 minus an edge; cube minus a vertex; Petersen minus a
  vertex; Petersen minus an edge.
* named cubic (14): K4, K3,3, prism, cube, Petersen, bridged-10, Tietze, bridged-14, Heawood,
  Frucht, Moebius-Kantor, Pappus, dodecahedron, Desargues.
* big cubic (3): flower snark J5 (20 vertices), Coxeter graph (28 vertices), Heawood (control).
* atlas (164): every graph with 3 to 7 vertices and maximum degree <= 3 that is connected (111),
  plus every disconnected one with 3 to 6 vertices (53).
* cubic (24): all 5 connected cubic graphs on 8 vertices and all 19 on 10 vertices (found by
  sampling; 5 and 19 match the known totals as I recall them, OEIS A002851, not retrieved in this review).

| group | graphs | non-Hamiltonian | Hamiltonian | A vs ham | B vs ham | C vs ham | A vs C |
|---|---|---|---|---|---|---|---|
| small + named | 55 | 34 | 21 | 0 disagreements | 0 | 0 | 0 |
| atlas | 164 | 135 | 29 | 0 | 0 | 0 | 0 |
| cubic 8, 10 | 24 | 2 | 22 | 0 | 0 | 0 | 0 |
| big | 3 | 2 | 1 | 0 | (skipped, m > 20) | 0 | 0 |
| total | 246 | 173 | 73 | 0 | 0 | 0 | 0 |

(Some graphs occur in more than one group.) **No disagreement between A, B, C and ham on any
graph; no non-Hamiltonian graph is statically feasible.** For the connected non-Hamiltonian
graphs the minimum number of odd tiles over connected spanning H was 4, 8 or 12 (never 2).
K1 (outside the theorem): A = B = C = feasible, reported separately, not counted.

## Check 5 - Facts 1-3 as a necessary condition

By hand: Fact 1 (a pair is used at most once), Fact 2 (p_f is a fixed-point-free involution on
N(f)), Fact 3 (neighbours of X in P = its partners) and the two consequences (at most 2 odd
tiles, P connected on the non-empty tiles) are correct for the rules of the paper (a standard
move deletes ALL common live features and needs at least one). No problem found.
By program: 4000 random instances (4-8 tiles, features on 2, 4 or 6 tiles), own brute force over
real game states vs own static test: 3550 solvable (all statically feasible), 133 statically
feasible but unsolvable (expected: the static condition is necessary, not sufficient), 317
neither, **0 violations** of "solvable implies statically feasible".

## Unresolved / not verified

* U1. No real-rules exhaustive search confirmed unsolvability of a J(G) with G non-Hamiltonian:
  `tiles.game.solve` on J(K2) (30 tiles) was still undecided after 3 000 000 nodes (242 s). So at
  the level of the actual game, "only if" rests on Facts 1-3 (hand-checked, plus Check 5) and not
  on a brute-force run.
* U2. The citation "HAMILTONIAN CYCLE is NP-complete for cubic planar 3-connected graphs (Garey,
  Johnson, Tarjan 1976)" was not retrieved in this review; verify against the source.
* U3. Section 4 ("if"), Lemmas 3-4, NP membership: not reviewed here (other lens).

## Remarks (wording only; none affects correctness)

* W1. Lemma 2, merged case: "Then o_P = o_Q = 1 = mu at this vertex ... and at every other vertex
  o_P = o_Q = mu = 0". Add the reason: a second merged pair (at this or another vertex) would
  give two more odd tiles, so mu = 1 here and 0 elsewhere.
* W2. Lemma 1, proof: "the two tiles U_km (m != k)" and "W_km or Q_m" use unordered indices,
  while U_ij, W_ij are defined only for i < j. Say "U_{km} means U_{min,max}".
* W3. Proof of "only if": say explicitly that G is simple is used twice (an active external link
  pairs tiles of two DIFFERENT gadgets; a connected 2-regular spanning subgraph of a simple graph
  is a Hamiltonian cycle), and that the argument needs only |V| >= 2 (for |V| = 1 the statement
  is false: one gadget alone is statically feasible).
* W4. Section 5: "U_ij and W_ij force A_ij = B_ij" is true only when U_ij, W_ij are even and not
  merged; with both links in state b (A = B = 1, m = 1) they are odd. Informal section, but the
  sentence should say "if U_ij is even".
* W5. Section 1: "tiles have 2 (Z), 4 (U, W), 6 or 7 (P, Q) features" - correct; it could add
  that 7 occurs exactly on used ports.
