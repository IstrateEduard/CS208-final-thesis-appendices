# Referee report: fidelity to the paper's rules, and the basic lemmas

Target: `research/tiles/tiles_np_complete.md` (Draft v0.1, 19 Nov 2026), Sections 1 to 4.
Lens: (1) is the note's decision problem exactly the paper's open problem; (2) Facts 1-3 and NP membership; (3) Theorem 2 and the claw remark; (4) consistency of the note's rule model with the paper's sharing-number-1 theorem.
Date of review: 19 Nov 2026. Checks script: `research/tiles/verification/referee_rules_checks.py` (runs in about 12 s).

## Verdict

**Correct with minor fixes** for Sections 1 to 4. I found no mathematical error and no rule mismatch. I could not break Facts 1-3, the NP-membership argument, Theorem 2 or the claw remark, by argument or by exhaustive/random search. All issues below are minor or wording. One item is unresolved in the strict sense (U1).

Consequence for the project goal ("show the problem is polynomial"): nothing in Sections 1-4 gives a way out. If Sections 5-6 also hold (not my lens; a small independent check passed, see C9), a polynomial algorithm for the teleport-free problem would give P = NP. What is polynomial: with teleports (paper Thm 4), sharing number 1 (paper Thm 24), every feature on exactly two tiles (note Thm 2).

## Unresolved

**U1. The paper never defines "solvable without teleport moves" as a formal term.**
The conference text (`references/papers/FUN2026.2_nyt_games.txt`) defines only "solvable with a single combo" (standard moves + forced teleports, lines 814-820) and then uses "solvable without teleport moves" informally (lines 821-822, 841-843, Thm 24 at 861-865, Conclusions 879-880). It contains no proof of Thm 4 or Thm 24 ("All the missing proofs can be found in the full version", line 181-182; "It can be proved that", line 858).
The note's sentence "Definitions are the paper's (Section 5)" is therefore slightly too strong for the key definition. The note's definition (a sequence of standard moves only, player-chosen start, clears everything) is the only reading I can find that is consistent with (a) the informal rules, (b) the paper's sentence "solving the puzzle without teleporting, implies solving the puzzle with a single combo", and (c) Thm 24 (verified computationally below).
I fetched the full version (arXiv HTML, 2509.10846) through a summarising web fetch, not verbatim. According to that summary, the full-version proof of Thm 24 models a play as a sequence of tiles in which consecutive tiles share a feature, revisits allowed, "whenever the edge {T, f} is traversed, the feature f is deleted from T", no teleport = each edge used once; and it gives no separate formal definition of "solvable without teleport moves". This agrees with the note. Because I did not read the full proof text myself, a human should confirm against the arXiv PDF. Not counted as an error.

## Point-by-point comparison of the rules (item 1)

| Question | Paper | Note Section 1 / `tiles/game.py` | Match |
|---|---|---|---|
| Who chooses the start tile | "The player begins the game by selecting an arbitrary tile"; "starting at some tile" | "The player starts on any tile"; `solve` tries every non-empty start | yes |
| May a move return to an earlier tile | "selecting a new tile to move to, distinct from the previous one" (only the immediately previous tile is excluded); Thm 24 needs revisits | revisits allowed, only `a == b` rejected | yes |
| Are ALL common live features deleted | "all the common non-deleted features between the two tiles are deleted" | "deletes all features that are currently on both X and Y, from both" | yes |
| Deletion is per tile, not global | "deleted from both tiles"; parity invariant of Thm 4 | per-tile masks | yes |
| Move between tiles sharing only already-deleted features | "Otherwise ... a teleport move" | rejected as teleport (`common == 0`) | yes |
| Forced teleports from an empty tile | allowed in "single combo", excluded by "without teleport moves" | excluded | yes |
| Empty tiles | allowed by Def. 21 (subsets of F); goal is "delete all the features from all the tiles" | harmless, never need a visit | yes (see M3) |
| Repeated tiles (multiset) | Def. 21: multiset | list of frozensets, indices distinct | yes |
| Sharing number | max over i != j of \|T_i ∩ T_j\| (Def. 23) | same (see W1 on wording) | yes |
| "Arbitrary sharing number" | general instances, no bound on Def. 23 | Thm 1 proves hardness already at sharing number 4, which is stronger | yes |

Discriminating instance for the revisit question: tiles {a,b}, {a,c}, {b,c} (sharing number 1). The structure graph has an Eulerian circuit, so Thm 24 says solvable; it is solvable only by returning to the start tile (0 -> 1 -> 2 -> 0). Under a "never revisit" reading it would be unsolvable, contradicting Thm 24. So revisits are part of the paper's model (check C8).

The reduction is also insensitive to the start-tile question: the walk of Section 6.2 can start at A_v for any vertex v (rotate the closed trail).

## Facts 1, 2, 3 and NP membership (item 2)

Read line by line; no objection.

- Fact 1 (pair used at most once). Holds for every sequence of standard moves, not only solutions: after a move X-Y the live sets of X and Y are disjoint and only shrink. Tiles must be read as multiset elements (indices); two equal tiles are two vertices of P. Tested on all solutions of 236 random instances (717 solutions): no pair repeated.
- Trail / parity / connectivity consequences: correct. Tested: the odd-degree tiles of P are exactly {first, last} when these differ, none otherwise.
- Fact 2 (partners). A feature cannot leave a tile alone: the only deletion rule removes it from both tiles of the move. p_f is a fixed-point-free involution on N(f). Tested, no failure.
- Fact 3 (neighbours in P = set of partners). A tile cannot have a neighbour in P that is not a partner, since every move is standard and deletes at least one common feature. Tested, no failure.
- NP membership. Bounds "at most n(n-1)/2 moves" and "at most size/2 moves" both correct and tested. Certificate = tile sequence, checked by simulation. Fine.

## Theorem 2 and the claw remark (item 3)

Proof is correct. Both directions checked by hand:
- (=>) every feature f on exactly {X, Y} forces p_f(X) = Y, so S ⊆ P; P ⊆ S by definition of a standard move; a solution is an Euler trail of P = S.
- (<=) on an Euler trail of S, when edge {X, Y} is used every common feature is still live on both, because only an X-Y move can delete it.

Brute force (my own solver, written from the paper's wording, no pruning):
- ALL instances with at most 5 tiles and at most 7 features, every feature on exactly two tiles (= all loopless multigraphs): 21 293 instances, 14 628 solvable, 0 disagreements with "S has an Eulerian trail".
- Same with at most 6 tiles and at most 5 features: 19 032 instances, 0 disagreements.
- 3 000 random instances with up to 8 tiles, up to 14 features, 40 % parallel features: 0 disagreements (against `tiles.game.solve`).

Claw remark: confirmed. X = {a1,a2,b1,b2,c1,c2}, {a1,a2}, {b1,b2}, {c1,c2}: structure graph has an Eulerian circuit (so an Euler trail from and to tile vertices), S is K_{1,3} with four odd vertices, and the puzzle is not solvable. The note gives no example for "or the other way round"; one is {a}, {a,b,c}, {b,c,d}, {d}: S is a path (Euler trail, solvable by 0 -> 1 -> 2 -> 3) while the structure graph has four odd tile vertices (degrees 1, 3, 3, 1) and no Euler trail. Verified.

## Consistency with the paper's sharing-number-1 theorem (item 4)

Thm 24 tested against the note's rule model, with "Euler trail" computed two independent ways (degree/connectivity formula; explicit search for a trail using every edge once that starts and ends on tile vertices):
- ALL multisets of at most 5 tiles over at most 4 features with sharing number <= 1: 3 941 instances, 133 solvable, 0 disagreements.
- ALL multisets of at most 4 tiles over at most 5 features: 10 203 instances, 194 solvable, 0 disagreements.
- 3 000 random instances (2-7 tiles, 2-8 features): 0 disagreements.

Convention used: an Euler trail must use every edge; isolated vertices (empty tiles) are ignored. See M3.

Additional model check: paper Thm 4 (solvable with standard moves + forced teleports iff every feature on an even number of tiles) holds in the same rule model on 3 000 random instances, 0 disagreements. This supports the "all common live features deleted from both tiles, per tile" reading.

## Issues (all minor or wording)

- **M1 (minor, Section 1).** "Definitions are the paper's (Section 5)." The paper does not formally define "solvable without teleport moves" (see U1). Suggested fix: say that this is the natural formalisation (single combo using standard moves only), and cite the paper's sentence "solving the puzzle without teleporting, implies solving the puzzle with a single combo" and Thm 24 as the consistency evidence.
- **M2 (minor, Section 4).** "Checking the Euler condition takes linear time." True, but the degree in S is the number of *distinct* neighbouring tiles, not |T|. Several features on the same pair must be merged first (radix sort of the feature -> pair list, or hashing). Using |T| gives the structure-graph degree and the wrong answer on the claw. Add one sentence.
- **M3 (minor, Sections 1 and 4).** Empty tiles and trivial instances. The note says "Ignore empty tiles" only inside Theorem 2. Say once in Section 1 that empty tiles are allowed by Def. 21 and never matter. Convention for the all-empty instance (S has no vertices): solvable with zero moves. Related paper edge case, not a note error: if "Eulerian trail" in Thm 24 is read as requiring a connected structure graph, then {a}, {a}, {} is solvable in the game but fails the test because of the isolated tile vertex. The reduction instances I(G) contain no empty tile, so Theorem 1 is unaffected.
- **M4 (minor, Section 7).** Rows 3 to 5 of the table point to `evidence/tiles/` instead of stating a result. At review time those runs were still in progress: `reduction_v2_all_graphs_n6.txt` had 59 completed rows and no summary line, `reduction_v2_maxdeg3_n7.txt` had 41 rows and no 7-vertex graph yet, `reduction_small_graphs_n6.txt` had 40 rows. All completed rows say OK. Only the 5-vertex row (30 of 30) is a finished result. The table should say "in progress" until the summary lines exist.
- **W1 (wording, Section 1).** "the largest |T_i ∩ T_j| over pairs of different tiles": write "over i != j". With a multiset, two equal copies {a,b}, {a,b} are a pair and give sharing number 2.
- **W2 (wording, Section 2).** "2 is easy and 4 is already hard": precise form is "all features on exactly two tiles is easy; features on two or four tiles is hard".
- **W3 (wording, Section 8).** "with teleports allowed, and with sharing number 1, the problem is still linear-time": should be "with teleports allowed, or without teleports at sharing number 1".
- **W4 (wording, Section 4 remark).** "or the other way round" has no example; add the one above.
- **R1 (reference, flag to verify).** Garey-Johnson-Tarjan 1976 is cited from memory in the note and I did not retrieve it either. The note already flags this. The DOI 10.4230/LIPIcs.FUN.2026.2 and arXiv 2509.10846 match lines 31-32 of the local paper text.

## Checks performed

- C1. Read the paper: informal Tiles paragraph (169-178), results paragraph (236-252), Section 5 (801-866), Conclusions (867-881).
- C2. Read note Sections 1-4 line by line, and Sections 5-8 once.
- C3. Read `tiles/game.py`: `simulate` and `solve_plain` implement exactly the rules; the three pruning rules of `solve` are sound (empty current tile; live-sharing connectivity; two non-current tiles with one live neighbour).
- C4. `tiles.game.solve`, `solve_plain`, `simulate` vs my independent solver and referee on 4 000 random general instances (repeated tiles, empty tiles, odd features): 0 disagreements.
- C5. Facts 1-3, both move bounds, and the parity statement on every solution of 236 random instances (717 solutions): 0 failures.
- C6. Theorem 2 exhaustive and random (numbers above): 0 disagreements.
- C7. Paper Thm 24 exhaustive and random, and paper Thm 4 random (numbers above): 0 disagreements.
- C8. Claw example, "other way round" example, revisit discriminator, edge cases ({a},{a},{}; all-empty; twin tiles; {f} x 4): all as expected.
- C9. Outside my lens, cheap: Theorem 3 with my own solver on all 43 connected labelled graphs with 2 to 4 vertices, and the explicit walk of Section 6.2 replayed by my own referee: 0 mismatches. `tiles/tests/smoke.py` passes.
- C10. Full version of the paper consulted through a summarising fetch of the arXiv HTML page only (see U1).

## Not verified

- The full-version proofs of Thm 4 and Thm 24, verbatim.
- Sections 5-6 of the note beyond C9 (other referees' lens).
- The Garey-Johnson-Tarjan reference.
