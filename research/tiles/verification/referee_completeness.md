# Referee report: Section 6.2 and the parameter claims of Theorem 1

Target: `research/tiles/tiles_np_complete.md` (draft v0.1, 19 November 2026).
Lens: Section 6.2 ("A spanning closed trail gives a solution"), the parameter claims of
Theorem 1, the source problem, and the logical chain Theorem 3 + NP membership => Theorem 1.
Date of this report: 19 November 2026. Status: COMPLETE except where marked UNRESOLVED.

## Verdict

**No error found in Section 6.2 or in the parameter claims of Theorem 1.** Every move of the
explicit walk is a standard move, the deleted sets are exactly the ones the note states, and
the board is empty at the end. This holds for closed trails that are not cycles (bowtie,
windmills, Euler circuits of K_n) and when v_1 is revisited in the middle of the trail.

Open items (none is a counterexample):

| # | Severity | Item |
|---|---|---|
| U1 | minor, UNRESOLVED | The attribution "HAMILTONIAN CYCLE is NP-complete in cubic graphs (Garey, Johnson, Tarjan 1976)" could not be confirmed from a source retrieved in this session. Only the bibliographic record was confirmed. See 3.3. |
| U2 | minor, PARTLY RESOLVED | The note's computer checks (Section 7) contain no cubic non-Hamiltonian graph, i.e. no "no" instance of the restricted class of Theorem 1: the smallest ones have 10 vertices (30 tiles) and both project solvers ran out of a 7-minute budget on them. I certified unsolvability for three such graphs (Petersen, a bridged 10-vertex graph, Tietze) by a different method that relies on Facts 1-3 only. Section 6.1 itself is outside my lens; I read it and found no gap. See 4.2. |
| O1 | minor | Three of the five rows of the Section 7 table point to evidence files whose runs had not finished at review time (see Section 5 of this report). |
| W1 | wording | 6.2 does not state that k >= 3. It is automatic (k = 0 is excluded because the trail is spanning and G has at least 2 vertices; k = 1, 2 are impossible in a simple graph), but one sentence would make the indices "modulo k" safe to read. |
| W2 | wording | 6.2 B-round: "the only move that can delete it from a B-tile is a move between B_{v_j} and B_{v_{j+1}}" is true only together with the previous clause (the A-tiles no longer carry it). As written it reads like a general rule; A_{v_j} -> B_{v_j} would also delete it if A_{v_j} still had it. |
| W3 | wording | Section 5 says I(G) "is computable in linear time". True for the construction; `tiles/reduction_v2.py::build_instance` is O(V*E) (it scans all edges for each vertex). Irrelevant for the theorem (polynomial either way). |
| W4 | wording | The note gives the move count only for Hamiltonian cycles (5n). The general count is 2k + 3\|V\| (k = number of trail edges); verified on every test. |

## 1. Section 6.2, move by move

Notation as in the note: trail v_1, e_1, ..., v_k, e_k, v_1; H = {e_1..e_k}; inc(w) = edges at w.
The only facts about the instance that are used:

* (I1) A_u ∩ A_v = B_u ∩ B_v = A_u ∩ B_v = {f_uv} if uv is an edge, empty otherwise (u != v);
* (I2) A_v ∩ B_v = {a_v} ∪ {f_e : e at v}; A_v ∩ C_v = {c_v}; B_v ∩ C_v = {d_v}.

Both are correct for simple G (checked against Section 5 by hand and by code: the tiles built by
`build_instance` are identical to the ones I typed independently from Section 5).

**Preliminary.** A closed trail in a simple graph that visits >= 2 vertices has k >= 3 and
v_j != v_{j+1} for all j. So every move of the A- and B-round is between different tiles.

**A-round (k moves).** Move j goes A_{v_j} -> A_{v_{j+1}}. By (I1) the two tiles share at most
f_{e_j}. An earlier move A_x -> A_y of the round deleted only f_xy, and xy != e_j because the
trail does not repeat edges and G has no parallel edges. So f_{e_j} is live on both, the move is
standard and deletes exactly {f_{e_j}}. A vertex visited several times causes no problem: each
visit uses different edges. After the round A_v = {a_v, c_v} ∪ {f_e : e in inc(v) \ H} for every v
(every vertex is on the trail, every H-edge was used once). CORRECT.

**Crossing (2 moves).** A_{v_1} -> C_{v_1} deletes exactly {c_{v_1}} (the only common feature; no
earlier move touched a C-tile). C_{v_1} -> B_{v_1} deletes exactly {d_{v_1}}. C_{v_1} is empty.
A_{v_1} = {a_{v_1}} ∪ non-H edge features. B_{v_1} is still complete except for d. CORRECT.

**B-round move j (k moves).** B_{v_j} -> B_{v_{j+1}} share at most f_{e_j} by (I1). A B-tile B_w
loses features only in (i) B-round moves along other trail edges, (ii) B_w -> C_w (only d_w),
(iii) A_w -> B_w, which deletes only what A_w still has, and A_w lost all H-features in the
A-round. So f_{e_j} is live on both tiles; the move is standard and deletes exactly {f_{e_j}}.
This also covers the move that leaves B_w right after a detour, and the moves through
B_{v_1} when v_1 is revisited in the middle. CORRECT.

**Detour at w (3 moves), first arrival at B_w, w != v_1.**
* B_w -> C_w: common = {d_w}. Live: d_w leaves B_w or C_w only on a B_w–C_w move, and this is the
  first one (first arrival). Deletes exactly {d_w}.
* C_w -> A_w: common = {c_w}. Live: A_w has only made A-round moves. Deletes exactly {c_w}. C_w empty.
* A_w -> B_w: A_w = {a_w} ∪ {f_e : e in inc(w) \ H}. B_w still has a_w and all non-H features
  (by (i)–(iii) above it has lost only d_w and some H-features). So the move is standard and
  deletes exactly {a_w} ∪ {f_e : e in inc(w) \ H}; A_w is empty. The H-features still on B_w are
  not on A_w, so they stay. CORRECT. This is where non-trail edges "ride": f_e for e = uw not in H
  is removed from A_w, B_w in w's detour and from A_u, B_u in u's detour (or in the last move if
  u = v_1). The two removals are independent; neither needs the other pair of tiles.

**Timing of the detour.** It must be at an arrival at B_w (the walk has to stand on B_w), after
the A-round (A_w must have lost its H-features, else A_w -> B_w would also delete H-features
that the B-round still needs), and at most once per vertex (C_w is empty afterwards). "First
arrival" satisfies all three. The note does not need "first"; any single visit works. Doing it
at every visit fails, and doing one at the return to v_1 fails, as expected (negative tests
in Section 2.3 below).

**v_1 revisited mid-trail.** The walk passes through B_{v_1} without a detour. B_{v_1} then holds
a_{v_1}, non-H features and the unused H-features; the next move uses a live H-feature. CORRECT.

**Last move.** When the B-round ends the walk is on B_{v_1} (the round is closed). B_{v_1} =
{a_{v_1}} ∪ {f_e : e in inc(v_1) \ H} = A_{v_1}. Common feature a_{v_1} is live, so the move is
standard and empties both tiles. CORRECT.

**Nothing left.** C_v: emptied in crossing / detour. A_w, w != v_1: emptied in the detour; every
w gets one because the trail is spanning. B_w, w != v_1: lost d_w, a_w, non-H features in the
detour and each H-feature in the B-round. A_{v_1}, B_{v_1}: last move. CORRECT.

**Move count.** k + 2 + k + 3(|V| - 1) + 1 = 2k + 3|V|. For a Hamiltonian cycle k = n: 5n. CORRECT.
Cross-check with Section 3: P has 3|V| + 2k edges (three forced pairs per vertex, two per
active edge) and the walk uses each pair exactly once (asserted in the tests).

## 2. Simulations

Scripts (all in `research/tiles/verification/`):

* `referee_completeness_lib.py` - my own rules engine (Python sets), my own Section 5 builder and
  my own Section 6.2 walk, typed from the note's text; imports nothing from `tiles/`.
  `play_with_note_claims` asserts after **every** move that the deleted set equals the set the
  note states for that phase, and asserts the three board states the note states (after the
  A-round, after each detour, at the end of the B-round).
* `referee_completeness_tests.py` - runs that, and also `tiles/reduction_v2.py::solution_from_closed_trail`
  against `tiles/game.py::simulate`, and checks that the two walks are identical move for move.
* `referee_completeness_nonham.py` - spot check of non-Hamiltonian cubic graphs (see 4.2).

### 2.1 Tile contents after every move

Feature names: a0 = a_{0}, f02 = f_{02}, etc. "source/target tile after" = contents after the move.

#### K4, Hamiltonian cycle 0-1-2-3, non-cycle edges 02 and 13 (20 = 5n moves)

Start board:

```
A0={a0,c0,f01,f02,f03}  B0={a0,d0,f01,f02,f03}  C0={c0,d0}
A1={a1,c1,f01,f12,f13}  B1={a1,d1,f01,f12,f13}  C1={c1,d1}
A2={a2,c2,f02,f12,f23}  B2={a2,d2,f02,f12,f23}  C2={c2,d2}
A3={a3,c3,f03,f13,f23}  B3={a3,d3,f03,f13,f23}  C3={c3,d3}
```

| # | phase | move | deleted (from both) | source tile after | target tile after |
|---|---|---|---|---|---|
| 1 | A-round | A0 -> A1 | {f01} | A0={a0,c0,f02,f03} | A1={a1,c1,f12,f13} |
| 2 | A-round | A1 -> A2 | {f12} | A1={a1,c1,f13} | A2={a2,c2,f02,f23} |
| 3 | A-round | A2 -> A3 | {f23} | A2={a2,c2,f02} | A3={a3,c3,f03,f13} |
| 4 | A-round | A3 -> A0 | {f03} | A3={a3,c3,f13} | A0={a0,c0,f02} |
| 5 | cross1 | A0 -> C0 | {c0} | A0={a0,f02} | C0={d0} |
| 6 | cross2 | C0 -> B0 | {d0} | C0={} | B0={a0,f01,f02,f03} |
| 7 | B-round | B0 -> B1 | {f01} | B0={a0,f02,f03} | B1={a1,d1,f12,f13} |
| 8 | detour1 | B1 -> C1 | {d1} | B1={a1,f12,f13} | C1={c1} |
| 9 | detour2 | C1 -> A1 | {c1} | C1={} | A1={a1,f13} |
| 10 | detour3 | A1 -> B1 | {a1,f13} | A1={} | B1={f12} |
| 11 | B-round | B1 -> B2 | {f12} | B1={} | B2={a2,d2,f02,f23} |
| 12 | detour1 | B2 -> C2 | {d2} | B2={a2,f02,f23} | C2={c2} |
| 13 | detour2 | C2 -> A2 | {c2} | C2={} | A2={a2,f02} |
| 14 | detour3 | A2 -> B2 | {a2,f02} | A2={} | B2={f23} |
| 15 | B-round | B2 -> B3 | {f23} | B2={} | B3={a3,d3,f03,f13} |
| 16 | detour1 | B3 -> C3 | {d3} | B3={a3,f03,f13} | C3={c3} |
| 17 | detour2 | C3 -> A3 | {c3} | C3={} | A3={a3,f13} |
| 18 | detour3 | A3 -> B3 | {a3,f13} | A3={} | B3={f03} |
| 19 | B-round | B3 -> B0 | {f03} | B3={} | B0={a0,f02} |
| 20 | last | B0 -> A0 | {a0,f02} | B0={} | A0={} |

Moves: 20. Non-empty tiles at the end: 0. Referee: ok.

#### Bowtie (triangles 0-1-2 and 2-3-4), trail 0,1,2,3,4,2: v_1 = 0 is a leaf, centre 2 is visited twice (27 = 2k + 3|V| moves, k = 6)

Start board:

```
A0={a0,c0,f01,f02}  B0={a0,d0,f01,f02}  C0={c0,d0}
A1={a1,c1,f01,f12}  B1={a1,d1,f01,f12}  C1={c1,d1}
A2={a2,c2,f02,f12,f23,f24}  B2={a2,d2,f02,f12,f23,f24}  C2={c2,d2}
A3={a3,c3,f23,f34}  B3={a3,d3,f23,f34}  C3={c3,d3}
A4={a4,c4,f24,f34}  B4={a4,d4,f24,f34}  C4={c4,d4}
```

| # | phase | move | deleted (from both) | source tile after | target tile after |
|---|---|---|---|---|---|
| 1 | A-round | A0 -> A1 | {f01} | A0={a0,c0,f02} | A1={a1,c1,f12} |
| 2 | A-round | A1 -> A2 | {f12} | A1={a1,c1} | A2={a2,c2,f02,f23,f24} |
| 3 | A-round | A2 -> A3 | {f23} | A2={a2,c2,f02,f24} | A3={a3,c3,f34} |
| 4 | A-round | A3 -> A4 | {f34} | A3={a3,c3} | A4={a4,c4,f24} |
| 5 | A-round | A4 -> A2 | {f24} | A4={a4,c4} | A2={a2,c2,f02} |
| 6 | A-round | A2 -> A0 | {f02} | A2={a2,c2} | A0={a0,c0} |
| 7 | cross1 | A0 -> C0 | {c0} | A0={a0} | C0={d0} |
| 8 | cross2 | C0 -> B0 | {d0} | C0={} | B0={a0,f01,f02} |
| 9 | B-round | B0 -> B1 | {f01} | B0={a0,f02} | B1={a1,d1,f12} |
| 10 | detour1 | B1 -> C1 | {d1} | B1={a1,f12} | C1={c1} |
| 11 | detour2 | C1 -> A1 | {c1} | C1={} | A1={a1} |
| 12 | detour3 | A1 -> B1 | {a1} | A1={} | B1={f12} |
| 13 | B-round | B1 -> B2 | {f12} | B1={} | B2={a2,d2,f02,f23,f24} |
| 14 | detour1 | B2 -> C2 | {d2} | B2={a2,f02,f23,f24} | C2={c2} |
| 15 | detour2 | C2 -> A2 | {c2} | C2={} | A2={a2} |
| 16 | detour3 | A2 -> B2 | {a2} | A2={} | B2={f02,f23,f24} |
| 17 | B-round | B2 -> B3 | {f23} | B2={f02,f24} | B3={a3,d3,f34} |
| 18 | detour1 | B3 -> C3 | {d3} | B3={a3,f34} | C3={c3} |
| 19 | detour2 | C3 -> A3 | {c3} | C3={} | A3={a3} |
| 20 | detour3 | A3 -> B3 | {a3} | A3={} | B3={f34} |
| 21 | B-round | B3 -> B4 | {f34} | B3={} | B4={a4,d4,f24} |
| 22 | detour1 | B4 -> C4 | {d4} | B4={a4,f24} | C4={c4} |
| 23 | detour2 | C4 -> A4 | {c4} | C4={} | A4={a4} |
| 24 | detour3 | A4 -> B4 | {a4} | A4={} | B4={f24} |
| 25 | B-round | B4 -> B2 | {f24} | B4={} | B2={f02} |
| 26 | B-round | B2 -> B0 | {f02} | B2={} | B0={a0} |
| 27 | last | B0 -> A0 | {a0} | B0={} | A0={} |

Moves: 27. Non-empty tiles at the end: 0. Referee: ok.

#### Bowtie, trail 2,0,1,2,3,4: v_1 = 2 is the centre and is revisited in the middle (moves 17-18 pass through B2 without a detour)

Start board:

```
A0={a0,c0,f01,f02}  B0={a0,d0,f01,f02}  C0={c0,d0}
A1={a1,c1,f01,f12}  B1={a1,d1,f01,f12}  C1={c1,d1}
A2={a2,c2,f02,f12,f23,f24}  B2={a2,d2,f02,f12,f23,f24}  C2={c2,d2}
A3={a3,c3,f23,f34}  B3={a3,d3,f23,f34}  C3={c3,d3}
A4={a4,c4,f24,f34}  B4={a4,d4,f24,f34}  C4={c4,d4}
```

| # | phase | move | deleted (from both) | source tile after | target tile after |
|---|---|---|---|---|---|
| 1 | A-round | A2 -> A0 | {f02} | A2={a2,c2,f12,f23,f24} | A0={a0,c0,f01} |
| 2 | A-round | A0 -> A1 | {f01} | A0={a0,c0} | A1={a1,c1,f12} |
| 3 | A-round | A1 -> A2 | {f12} | A1={a1,c1} | A2={a2,c2,f23,f24} |
| 4 | A-round | A2 -> A3 | {f23} | A2={a2,c2,f24} | A3={a3,c3,f34} |
| 5 | A-round | A3 -> A4 | {f34} | A3={a3,c3} | A4={a4,c4,f24} |
| 6 | A-round | A4 -> A2 | {f24} | A4={a4,c4} | A2={a2,c2} |
| 7 | cross1 | A2 -> C2 | {c2} | A2={a2} | C2={d2} |
| 8 | cross2 | C2 -> B2 | {d2} | C2={} | B2={a2,f02,f12,f23,f24} |
| 9 | B-round | B2 -> B0 | {f02} | B2={a2,f12,f23,f24} | B0={a0,d0,f01} |
| 10 | detour1 | B0 -> C0 | {d0} | B0={a0,f01} | C0={c0} |
| 11 | detour2 | C0 -> A0 | {c0} | C0={} | A0={a0} |
| 12 | detour3 | A0 -> B0 | {a0} | A0={} | B0={f01} |
| 13 | B-round | B0 -> B1 | {f01} | B0={} | B1={a1,d1,f12} |
| 14 | detour1 | B1 -> C1 | {d1} | B1={a1,f12} | C1={c1} |
| 15 | detour2 | C1 -> A1 | {c1} | C1={} | A1={a1} |
| 16 | detour3 | A1 -> B1 | {a1} | A1={} | B1={f12} |
| 17 | B-round | B1 -> B2 | {f12} | B1={} | B2={a2,f23,f24} |
| 18 | B-round | B2 -> B3 | {f23} | B2={a2,f24} | B3={a3,d3,f34} |
| 19 | detour1 | B3 -> C3 | {d3} | B3={a3,f34} | C3={c3} |
| 20 | detour2 | C3 -> A3 | {c3} | C3={} | A3={a3} |
| 21 | detour3 | A3 -> B3 | {a3} | A3={} | B3={f34} |
| 22 | B-round | B3 -> B4 | {f34} | B3={} | B4={a4,d4,f24} |
| 23 | detour1 | B4 -> C4 | {d4} | B4={a4,f24} | C4={c4} |
| 24 | detour2 | C4 -> A4 | {c4} | C4={} | A4={a4} |
| 25 | detour3 | A4 -> B4 | {a4} | A4={} | B4={f24} |
| 26 | B-round | B4 -> B2 | {f24} | B4={} | B2={a2} |
| 27 | last | B2 -> A2 | {a2} | B2={} | A2={} |

Moves: 27. Non-empty tiles at the end: 0. Referee: ok.

### 2.2 Bulk tests (all passed)

Command: `python3 research/tiles/verification/referee_completeness_tests.py` (about 3 s, seed fixed).
For every case: (a) my referee with the note's claimed deletion set asserted at every move,
(b) the project's walk generator replayed by the project's referee, (c) the two walks equal move
for move, (d) number of moves = 2k + 3|V|, (e) no pair of tiles used twice.

| Family | Cases | What it exercises |
|---|---|---|
| random cubic Hamiltonian graphs (random Hamiltonian cycle + random perfect matching, no parallel edges), n = 4, 6, ..., 58 six times each and n = 100, 150, 200, 250, 300, 400 three times each; random rotation and direction of the cycle | 186 | one non-trail edge at every vertex; **5n moves confirmed in all 186** |
| random connected spanning Eulerian subgraph H (Hamiltonian cycle + random edge-disjoint cycles) plus random non-H edges, n = 5 .. 120, random start vertex and direction | 400 | vertices of H-degree 4 and more (up to 22), non-trail edges at multiply visited vertices |
| same with H a random "cactus" of cycles (no Hamiltonian cycle inside H) | 200 | closed trails that are far from cycles |
| in 389 of these 600 runs v_1 has H-degree >= 4 | | v_1 revisited in the middle of the trail |
| bowtie: 5 hand-picked listings + all 6 rotations in both directions | 17 | v_1 = leaf, v_1 = centre |
| bowtie + 4 chords not on the trail | 3 | non-trail edges at v_1 and at the centre |
| windmill graphs (m = 2 .. 7 triangles at one centre), start at centre and at leaves | 18 | a vertex visited up to 7 times |
| K_5, K_7, K_9, K_11, K_13 with a full Euler circuit | 5 | every vertex visited (n-1)/2 times, H = E |
| K_4 .. K_12 (even) with a Hamiltonian cycle; K_6 .. K_12 minus a perfect matching as trail | 9 | up to 9 non-trail edges per vertex; exactly one non-trail edge per vertex with many revisits |
| K_{2,2}, K_{2,4}, K_{4,4}, K_{4,6} Euler circuits | 4 | bipartite |
| C_3 .. C_11, K4, prism, 3-triangle cactus | 14 | smallest cases; 5n confirmed for the Hamiltonian ones |

Result: 0 failures.

### 2.3 Negative controls

The referees are not vacuous: a non-spanning closed trail, an open trail, a closed walk that
repeats an edge and a Hamiltonian path order that is not a cycle are all rejected by
`tiles/game.py::simulate` (teleport detected, or features remain). Walk variants that the note
does not claim also fail in my referee: detour at every visit (bowtie: move 26, B_2 -> C_2 has
no live common feature), a detour at the return to v_1 (C_{v_1} already empty), last move
omitted (a_{v_1} remains on two tiles).

## 3. Parameter claims of Theorem 1 (G cubic, n vertices, 3n/2 edges)

### 3.1 Checked by hand and on 186 random cubic graphs (n = 4 .. 400; sharing number computed for the 171 with n <= 100)

| Claim | Check | Result |
|---|---|---|
| every feature on exactly 2 or 4 tiles | a_v: A_v, B_v. c_v: A_v, C_v. d_v: B_v, C_v. f_uv: A_u, B_u, A_v, B_v. 3n features on 2 tiles, 3n/2 on 4. | correct |
| every tile has 2 or 5 features | \|A_v\| = \|B_v\| = 2 + 3, \|C_v\| = 2 | correct |
| sharing number is 4 | A_v ∩ B_v = {a_v} + 3 edge features = 4; every other pair shares <= 1 | correct, exactly 4 |
| no two tiles equal as sets | c_v is only on A_v, C_v and a_v is on A_v, not on C_v; d_v likewise for B_v | correct |
| 3\|V\| tiles, size 6\|V\| + 4\|E\| | sum of (2 + deg) twice plus 2 per vertex; = 12n for cubic | correct |
| polynomial reduction | output has 3n tiles and size 12n; written in O(V + E) | correct |

Extra sanity check: the sharing number 4 is not an artefact of duplicated features. In I(G) no
two features lie on the same set of tiles (checked on I(Petersen): 45 features, 45 distinct
supports), so merging "twin" features does not reduce the sharing number to 1.

### 3.2 Direction of the reduction

G -> I(G) maps an instance of HAMILTONIAN CYCLE (known hard) to an instance of TELEPORT-FREE
TILES (target), in polynomial time, with "G Hamiltonian <=> I(G) solvable" (Theorem 3, maximum
degree <= 3). That is the right direction for NP-hardness of TILES. Cubic simple graphs have
>= 4 vertices, so the hypothesis "at least 2 vertices" holds.

### 3.3 The source problem (U1)

From memory, Garey, Johnson and Tarjan prove HAMILTONIAN CIRCUIT NP-complete for planar, cubic,
3-connected graphs (hence simple), which is what the note needs. **I could not confirm the
"cubic" part from a source retrieved in this session.** What I did retrieve:

* a web search result giving the record: SIAM Journal on Computing 5(4), 704-714, 1976,
  doi:10.1137/0205049 (title and authors as in the note). To be verified against the publisher page;
* the Wikipedia article "Hamiltonian path problem", which lists "undirected planar graphs of
  maximum degree three" with a different reference (Garey, Johnson, Stockmeyer, STOC 1974) and
  does not mention the 1976 paper.

Consequence if the cubic attribution were wrong: the headline "TELEPORT-FREE TILES is
NP-complete" is unaffected, because Theorem 3 holds for every simple graph and HAMILTONIAN
CYCLE / spanning closed trail in general graphs suffices. Only the four bullet parameters of
Theorem 1 depend on the cubic restriction (with "maximum degree 3" instead one gets tiles with
2 to 5 features and sharing number at most 4). Action: read the abstract of the 1976 paper on
the publisher page before external use.

## 4. Does Theorem 1 follow? Consistency

### 4.1 Logical chain

* NP membership (Section 3): a certificate is the sequence of tiles; by Fact 1 its length is at
  most n(n-1)/2, also at most size/2 because every standard move deletes >= 2 feature
  occurrences. Replaying is polynomial. Holds for all instances, hence for the restricted class. Correct.
* NP-hardness: Theorem 3 (both directions) + source problem + 3.1 + 3.2. Correct given
  Theorem 3. The direction 6.2 is verified here. The direction 6.1 is another referee's lens; I
  read it and found no gap (the pairing of the four tiles of f_e has exactly the three stated
  shapes; deg_P(A_v) = deg_P(B_v) = 2 + s_v; the parity and connectivity steps are sound), but
  see U2.

### 4.2 Non-Hamiltonian cubic graphs (U2)

The project's exact solvers (`tiles/game.py::solve`, `tiles/satsolver.py::solve_sat`) did not
finish within 7 minutes on the two smallest non-Hamiltonian cubic graphs (10 vertices, 30 tiles;
script `referee_completeness_nonham.py`). So the note's own Section 7 evidence contains **no
cubic non-Hamiltonian graph**: Section 7 covers maximum degree 3 only up to 7 vertices, and I
enumerated all labelled connected simple cubic graphs on 4, 6 and 8 vertices (1, 70 and 19320
of them) and every one is Hamiltonian. The "no" instances in Section 7 are subcubic, not cubic.

I closed this gap partially with `referee_completeness_partner_enum.py`. It uses only the
general Facts 1-3 of Section 3 and generic code (no knowledge of the gadget): it enumerates every
combination of perfect matchings p_f (3 choices per 4-tile feature), builds the pair graph P as
in Fact 3 and tests the two necessary conditions of Fact 1 (at most two odd-degree tiles; P
connected over all tiles). Zero surviving combinations is a certificate of unsolvability.

| Graph | cubic | Hamiltonian (own brute force) | combinations | pass parity | pass parity + connectivity | conclusion |
|---|---|---|---|---|---|---|
| K4 (control) | yes | yes | 3^6 = 729 | 81 | 48 = 3 cycles x 2^4 | not excluded; solvable by the 6.2 walk |
| K_{3,3} (control) | yes | yes | 3^9 = 19683 | 529 | 384 = 6 cycles x 2^6 | not excluded; solvable |
| cube Q3 (control) | yes | yes | 3^12 | 3425 | 1536 = 6 cycles x 2^8 | not excluded; solvable |
| two K4-minus-edge blocks joined by a bridge, 10 vertices | yes | no | 3^15 | 16641 | 0 | **unsolvable** |
| Petersen graph | yes | no | 3^15 | 21249 | 0 | **unsolvable** |
| Petersen with one vertex replaced by a triangle (Tietze), 12 vertices | yes | no | 3^18 | 134217 | 0 | **unsolvable** |

The survivor counts on the controls equal (number of Hamiltonian cycles) x 2^n, exactly what
Section 6.1 predicts (each active edge can be paired A-A/B-B or A-B/B-A). This is consistent
with Theorem 3 on cubic graphs with and without Hamiltonian cycles. It is still a check of
six graphs, not a proof; U2 stays open in the sense that the exhaustive rule-level solvers
never confirmed a cubic "no" instance.

### 4.3 Theorem 1 versus Theorem 2

No contradiction. Theorem 2 covers instances in which every feature is on exactly two tiles.
The instances I(G) always contain features on four tiles (one per edge). Hardness on the
larger class "2 or 4 tiles" and easiness on the subclass "2 tiles" are compatible.
I also tested Theorem 2 itself: on 4000 random instances with every feature on exactly two
tiles (2-6 tiles, 1-9 features) the unpruned exhaustive solver `solve_plain` agrees with "S is
connected with 0 or 2 odd vertices" in every case. The note's example after Theorem 2
(structure graph Eulerian, puzzle unsolvable) is correct, and so is "the other way round":
{a1,a2,b}, {a1,a2,c}, {b,c,d1,d2,e}, {d1,d2,e} is solvable, S has an Eulerian trail, the
structure graph has four odd tile vertices.

### 4.4 Theorem 1 / Theorem 2 versus the paper

* Paper, Theorem 24 (sharing number 1 => linear time): I(G) has sharing number 1 + maxdeg(G),
  which is 4 for cubic G and 1 only if G has no edges. No overlap with the hard instances.
  Of the 4000 random instances above, 1235 have sharing number <= 1; on all of them Theorem 24's
  criterion (Eulerian trail of the structure graph with both ends on tile vertices), Theorem 2's
  criterion and brute force agree.
* Paper, Theorem 4 (with teleports: solvable iff every feature is on an even number of tiles):
  I(G) always satisfies this (2 or 4), so every I(G) is solvable WITH teleports. No conflict.
* The definitions in Section 1 of the note match the paper (lines 170-180 and Section 5 of
  `references/papers/FUN2026.2_nyt_games.txt`): standard move = share at least one non-deleted
  feature, delete all common non-deleted features; tiles form a multiset; size = sum of |T_i|;
  sharing number = max pairwise intersection.

### 4.5 Relation to the request "prove it can be solved in polynomial time"

Within my lens the NP-completeness proof stands. If it is correct, a polynomial-time algorithm
for TELEPORT-FREE TILES with arbitrary sharing number exists only if P = NP. Polynomial time is
available for the paper's cases (teleports allowed; sharing number 1) and for Theorem 2
(every feature on exactly two tiles).

## 5. Other observations (outside my lens, reported for completeness)

* O1 (minor). Section 7 of the note points to `evidence/tiles/` for three rows. At the time of
  this review (19 November 2026, 01:39 local) those runs were still in progress: 
  `reduction_v2_all_graphs_n6.txt` had 36 of the 112 six-vertex graphs and no summary line,
  `reduction_v2_maxdeg3_n7.txt` had one seven-vertex graph and no summary line,
  `reduction_small_graphs_n6.txt` had no summary line. No mismatch in the lines present. Only
  the n <= 5 row (30 of 30) is complete. The note should cite these rows only once each file
  ends with its "graphs tested ... mismatches: 0" line.
* O2. Nothing in 6.2 depends on G being cubic or on the trail being a cycle; the walk and its
  proof are valid for every simple graph with a spanning closed trail.

## Sources retrieved in this session

* Project files: the note, `tiles/game.py`, `tiles/reduction_v2.py`, `tiles/satsolver.py`,
  `references/papers/FUN2026.2_nyt_games.txt`.
* Web search result for the Garey-Johnson-Tarjan record (journal, volume, pages, DOI only).
* https://en.wikipedia.org/wiki/Hamiltonian_path_problem (list of NP-complete restrictions).
