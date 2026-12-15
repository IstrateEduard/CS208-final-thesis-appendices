# Referee report: "IF" direction of Theorem 5, Theorem 4 parameters, Corollary, Section 6

Target: `research/tiles/tiles_sharing2.md` (draft v0.1, 19 Nov 2026).
Lens: Section 4 (a Hamiltonian cycle gives a teleport-free solution), the statement of
Theorem 4, the dichotomy corollary, and Section 6 against `evidence/tiles/`.
Status: COMPLETE. Written by an AI referee; nothing here has been checked by a human.

## Verdict

No error found in the "if" direction. The plan, the walk, Lemma 3 and Lemma 4 are correct as
written, for every port pattern, for both orders a_t < b_t and a_t > b_t, with the third port
unused or carrying a non-cycle edge. The parameter claims of Theorem 4 hold. The logic of the
Corollary is sound. Remaining points are wording/minor (list in Section 5 below) and three things
I could not verify from primary material (Section 6 below).

Scope limit: I did NOT referee the "only if" direction (Lemmas 1-2, Section 3) nor Facts 1-3.
The "if" direction does not use Facts 1-3 at all (it exhibits an explicit walk), so it does not
depend on them. Theorem 4 as a whole still needs the "only if" direction.

## 1. Line-by-line check of Section 4

Notation as in the note. n >= 3 and G simple give v_{t-1} != v_{t+1}, hence a_t != b_t, so
i < j and U_ij, W_ij exist. (The note never says a_t != b_t; see wording item W2.)

**The plan** is a valid choice of state for every feature: for each feature f the plan pairs
partition N(f) (private features: the only possible pair; al_ij, be_ij: state "a" or "ride" of
Section 2; x_e: "ride" or the straight P-P / Q-Q state). Checked by program on every instance.

Labels that result (derived by hand, confirmed by program):

| pair | label |
|---|---|
| P_kQ_k | h_k, plus x_e if port k carries a non-cycle edge |
| P_kZ_k, Q_kZ_k | z_k, z'_k |
| P_iU_ij / W_ijQ_j | pu_ij / wq_ij, plus al_ij unless ij is the selected pair at this vertex |
| U_ijP_j / Q_iW_ij | up_ij / qw_ij, plus be_ij unless ij is the selected pair |
| selected ij only: P_iW_ij, U_ijQ_j | al_ij |
| selected ij only: U_ijQ_i, P_jW_ij | be_ij |
| cycle edge: P_b(v_t)P_a(v_{t+1}), Q_b(v_t)Q_a(v_{t+1}) | x_e |

**The walk, first lap.** At v_t the lap uses the two pairs {P_i W_ij, P_j W_ij} of the selected
ij: in the order P_iW, WP_j if a_t = i < b_t = j and in the order P_jW, WP_i if a_t = j > b_t = i.
Both pairs are in PL in both cases, and so is the P-P pair of the cycle edge. Pairs of different
gadgets are different, so all 3n pairs are distinct. After step t = n the walk stands on
P_{a_{n+1}}(v_{n+1}) = P_{a_1}(v_1): the lap is closed. Correct.

**Lemma 3.** Degrees in PL, recomputed directly from the plan (not via Lemma 1): P and Q of the
two cycle ports 6, P and Q of the third port 4, selected U, W 4, other U, W 2, Z 2. This agrees
with the note. The lap is a closed trail, so the remainder has even degrees. The lap uses only
P-W and P-P pairs, so all private pairs and all Q-Q pairs survive; the private pairs connect a
gadget and the Q-Q pairs connect consecutive gadgets. The rest has degree >= 2 at every tile
(in particular 4 at the start tile P_{a_1}(v_1)), so "any Eulerian circuit from there" exists.
Correct.

**Lemma 4.**
- (i) is sound. If an earlier move deleted f from X, then by the induction hypothesis f is in the
  label of that move's pair e', i.e. e' is a plan pair of f, and X is in e'. The plan pairs of f
  are disjoint, so e' = {X, p_f(X)} = e, which has not been used. Same for Y.
- (ii), case list. e in PL has a non-empty label, so a further common feature g means X, Y
  share two features. The six such pair types listed in the note are exactly those of the table
  in Section 1 (table re-derived by program on 148 graphs, 0 differences). U_ijW_ij is never in
  PL (no link is in state b). For the other five the "ride" state of the link is the pair
  itself, so g not in L(e) means the link is active, and then:

  | pair | link g active | deleted in lap from | tile of the pair that lost g |
  |---|---|---|---|
  | P_kQ_k | x_e, cycle edge | both P-tiles of e | P_k |
  | P_iU_ij | al_ij | P_i, W_ij | P_i |
  | U_ijP_j | be_ij | P_j, W_ij | P_j |
  | Q_iW_ij | be_ij | P_j, W_ij | W_ij |
  | W_ijQ_j | al_ij | P_i, W_ij | W_ij |

  Nothing is missing, and none of the five pair kinds is used inside the lap. For lap moves
  the two tiles share one feature only (P_i,W_ij: al_ij; P_j,W_ij: be_ij; P,P of two gadgets:
  x_e). Correct.
- "Could a rest move delete a feature intended for a later pair, or delete nothing?" No:
  (i)+(ii) give "live common features = L(e)" at the moment e is used, and L(e) is non-empty.

**Proof of "if".** Each (tile, feature) incidence lies in exactly one plan pair, each pair is
used once and deletes its label. Correct.

**Not needed secretly.** Cubic: no (degree-2 vertices: third port unused, P_3/Q_3 have 6
features, everything above unchanged). Connected: implied by the Hamiltonian cycle. The
hypothesis n >= 3 IS needed (for a_t != b_t); for n = 1 the equivalence is false in the other
direction (J(K1) passes the parity+connectivity test, and the project's brute force reported
"one gadget, no edges ... solvable=True" in `evidence/tiles/share2_bruteforce_small.txt` as read at 01:44; that file was being regenerated later), so "at least 3 vertices" cannot be weakened to 1.

## 2. Program tests (all scripts and outputs are in this folder)

Own code, written from the paper text and the note, importing nothing from `tiles/`:
`myref.py` (referee with Python sets; J(G) with an arbitrary port map; the plan with labels;
two random Eulerian-circuit generators: random Fleury with bridge avoidance, random splice).
`checks.py` runs, per instance: my J(G) == `tiles.reduction_share2.build`; my PL and lap ==
`planned_edges`; plan pairs partition N(f); lap pairs distinct, in PL, closed; degrees equal
the values stated in Lemma 3; rest even, connected, spanning; every lap move deletes exactly
its label; **static certificate**: after the lap, for every remaining pair e = {X,Y},
live(X) ∩ live(Y) = L(e); replay of random circuits with "deleted set == label" at every move;
replay of the code's own walks by my referee and by `tiles.game.simulate`.

The static certificate is order-independent: together with argument (i) it proves, for that
instance, that EVERY Eulerian circuit of the rest works, not only the sampled ones. The
condition is local (one gadget and its port pattern), so the pattern coverage below matters
more than the number of graphs.

| Test | What | Result |
|---|---|---|
| T1 `t1_small.py` | K3, C4..C7, K4, K4-e, prism, K3,3, cube, Heawood; all directed Hamiltonian cycles (6 for Heawood), every start vertex | 370 instances, all checks passed; all 9 transitions (b_t, a_{t+1}) occurred |
| T2A `t2_ports.py` | my J(G) with EVERY injective port assignment (also degree-2 vertices on ports {1,3}, {2,3}: more general than the note) x all directed Hamiltonian cycles on K3, C4, K4-e, K4, C5; 600 random port maps each on prism, K3,3, cube, C6+chord, C8+2 chords | 31,944 instances, all passed; all 12 patterns (a_t, b_t, used ports) occurred |
| T2B `t2_ports.py` | the code's `build` + `solution_from_cycle` under ALL vertex relabelings of K4, K4-e, C5+chord, prism, K3,3, C6+2 chords x all directed Hamiltonian cycles | 16,272 walks, accepted by both referees; all 8 patterns possible under the note's port rule occurred |
| T3 `t3_circuits.py` | random Eulerian circuits of the rest (2/3 Fleury, 1/3 splice) on K3 (3000), C4 (1500), K4 (2000), K4-e (1000), prism (1500), K3,3 (1500), cube (600), Heawood (200), random cycle direction/start | 11,300 circuits, all distinct, all accepted, deleted == label at every move, both referees |
| T3 control | random Eulerian circuit of ALL of PL without doing the lap first (not claimed by the note) | 2,259 of 2,260 rejected, so the referees do reject and the lap is necessary |
| T4 `t4_large.py` | random Hamiltonian graphs of max degree 3 (cycle + random perfect/partial chord matching, random labels) n = 6..400, odd n up to 101; networkx random cubic graphs n = 6..24 with a Hamiltonian cycle found by search (193), forward, reversed, shifted start | 840 instances, all passed (largest: 6000 tiles) |
| T5 `t5_referee_params.py` | my referee vs `tiles.game.simulate` on 20,000 random (instance, sequence) pairs | 0 disagreements (270 accepting, 19,730 rejecting sequences) |
| T6 same file | Theorem 4 parameters and the Section 1 table on 148 graphs (all 111 connected graphs with 3..7 vertices and max degree 3; 37 cubic incl. Petersen, Heawood, Pappus, dodecahedron, random cubic up to 40 vertices; 4 disconnected) | 0 mismatches |
| T7 same file | Theorem 5 on disconnected / non-cubic graphs via `static_feasible` (rests on Facts 1-3) | 3 isolated vertices, 2 triangles, triangle+K1, triangle+pendant, C4+K1, P3: infeasible, as the theorem says; K1: feasible (outside the theorem); K2: infeasible |
| T8 `t6_misc.py` | `tiles.reduction.hamiltonian_cycle` (source of the "ham" column in the evidence) vs my enumeration on 232 graphs | 0 disagreements |

Outputs: `out_t1_small.txt` ... `out_t6_misc.txt`; one explicit accepted walk for K3 (81 moves,
with the deleted features per move) is in `example_K3_walk.txt`.

No counterexample was found by any test.

## 3. Theorem 4 parameters, source problem, Corollary

- Sharing number is exactly 2 for every G (P_i and U_ij always share pu_ij, al_ij); every
  feature is on exactly 2 or 4 tiles; tile sizes are 2 (Z), 4 (U, W), 6 or 7 (P, Q), exactly
  {2, 4, 7} for cubic G; 15|V| tiles; size 66|V| + 4|E|, so linear-time construction. Verified
  by program (T6). The example tiles P_1, U_12, Z_1 in Section 1 are right.
- Source problem: the note uses HAMILTONIAN CYCLE for max degree 3 and cites Garey, Johnson,
  Tarjan 1976 for cubic planar 3-connected graphs. Such graphs are simple with >= 4 vertices,
  so they satisfy the hypotheses of Theorem 5. Reduction is polynomial. NP membership is taken
  from the companion note (at most n(n-1)/2 moves by Fact 1; the argument is immediate).
- Corollary. s = 1: the paper's theorem (FUN version Theorem 24, text line 861) is stated for
  "sharing number 1"; its summary of results (lines 249-252) says "any two tiles share at
  most one feature". Sharing number 0 is trivial (every feature on at most one tile: solvable
  iff there are no features). So "at most 1" is covered. s >= 2: the class "sharing number at
  most s" contains all J(G), which have sharing number exactly 2, so hardness is inherited;
  membership is general. The Corollary is correct as worded. It does not claim hardness for
  "sharing number exactly s" with s >= 3, and the note gives no argument for that.

## 4. Section 6 against `evidence/tiles/`

- Row 2 (`both_reductions_structural.txt`): the file exists and is complete (it was still
  being written when I started; final line "graphs: 234 Hamiltonian: 142 non-Hamiltonian: 92
  mismatches: 0 time: 366.6s"). 234 rows = 111 atlas + 12 named + 5 + 19 + 85 cubic on
  8/10/12 vertices + 2 bridged. All 142 Hamiltonian rows have share2 "feasible=True replay=ok",
  all 92 non-Hamiltonian rows "feasible=False"; share=2 and tiles=15n in every row. This
  matches the note. Petersen, Heawood, Pappus, dodecahedron are present.
- Row 3 (`solver_crosscheck_20000.txt`): exists; "instances: 20000 ... disagreements: 0
  (SAT also checked on 1000)". Matches the note, with the caveat in M2 below.
- Row 1 ("K3, K4, prism, K3,3 and 87 random cubic Hamiltonian graphs with 6 to 50 vertices ...
  (inline test) ... all accepted"): NO script and NO output file exists for this row
  (`tiles/reduction_share2.py` contains no test; `tiles/tests/` has only `smoke.py`, which does
  not mention it). The claim cannot be checked as stated. My T1/T4 re-run an equivalent and
  larger test, which passes.

## 5. Issues (none affects correctness of the "if" direction)

- M1 (minor, Section 6 row 1). Result reported without a reproducible script or evidence file.
  Fix: add a script under `tiles/experiments/` and its output, or cite the tests in this folder.
- M2 (minor, Section 6 rows 2-3). The evidence replays use only Hierholzer circuits with
  shuffled adjacency lists, 3 per graph, and only the project's own referee; that is thin
  support for "ANY Eulerian circuit". Also only connected graphs are in the evidence, and the
  SAT model used for "only if" was cross-checked on 1,000 of the 20,000 instances. Fix: say so,
  or cite T2-T3/T7 here.
- W1 (wording, Lemma 4 (ii)). "An active link has lost one of the two tiles X, Y during the
  first lap" should read "has been deleted from at least one of the two tiles X, Y".
- W2 (wording, start of Section 4). State that a_t != b_t because n >= 3 and G is simple;
  this is where n >= 3 is used, and it is what makes i < j and the lap pairs distinct.
- W3 (wording, Lemma 3). "Degrees in PL are given by the formulas of Lemma 1 (which only use
  the partner structure)": Lemma 1 is stated for a fixed solution and its proof starts from
  Fact 3. Say instead that deg_PL(X) is by definition the number of distinct plan partners of
  X and that the computation in the proof of Lemma 1 applies verbatim.
- W4 (wording, "The plan"). "Choose the following state for every feature" lists only links;
  add that private features have their only possible pair. In Lemma 4 (ii) add the half
  sentence "L(e) is non-empty because e is in PL", which is what forces "exactly two".
- W5 (wording, Corollary). The paper's theorem is for sharing number exactly 1; add one line
  for sharing number 0, or cite the paper's "at most one feature" phrasing.

## 6. Not verified by me (unresolved, low risk)

1. Garey-Johnson-Tarjan 1976: I did not read the original paper. Support available locally:
   the Crossref abstract quoted in `research/tiles/novelty_check.md` ("planar, cubic,
   triply-connected ... NP-complete") and the citation in `references/papers/2405.08377.txt`
   line 29. Verify against the paper before external use.
2. The locality claim behind "8 (12) port patterns cover all graphs" is my own hand argument;
   the per-instance certificate itself is machine-checked on about 49,000 instances.
3. "Only if" direction, Lemmas 1-2 and Facts 1-3: outside my lens, not checked here. T7 used
   `static_feasible`, which depends on them.
