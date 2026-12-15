# Independent reimplementation check of tiles_sharing2.md (sharing number 2)

Reviewer lens: independent reimplementation. Written without reading tiles/reduction_share2.py,
tiles/static_solver.py or tiles/static_sat.py. tiles.game was used only at the very end, as a
black box (Instance, simulate, solve).

Status: COMPLETE except where marked "not finished" below.

## Verdict

No error found. Every computation I ran agrees with Theorem 5 and with Lemmas 1-4.
0 mismatches. Two things remain unverified by me and should be counted as open:

1. The "only if" direction is confirmed only through Facts 1-3 of tiles_np_complete.md
   (structural infeasibility). A rule-level confirmation on the smallest non-Hamiltonian
   instance, the single edge (30 tiles), was attempted by raw brute force and by a rule-level
   SAT encoding; see section 3 for what finished.
2. I checked instances, not the general proof. I read the proofs of Lemmas 1-4 and found no
   wrong step, only the two small exposition gaps listed in section 6.

## 1. Files (all in this folder)

| file | what |
|---|---|
| engine.py | rules engine, referee, memoised brute force over game states (paper text only) |
| brute.cpp | the same brute force in C++ (memo table is direct-mapped, so exactness is kept) |
| bmc.py | rule-level SAT encoding of the game itself (no Facts 1-3) |
| builder.py | J(G) from Section 1 of the note |
| structural.py | SAT model of Facts 1-3: one perfect matching per feature, at most 2 odd tiles, connectivity by lazy cuts; plus a plain enumerator |
| gadget_enum.py | second, SAT-free exact method (all 3^6 internal states per gadget, all 3^|E| external states) and the check of Lemma 1 |
| walk.py | Section 4: plan PL, first lap, my own Hierholzer circuit; my own Hamiltonian-cycle brute force |
| run_graphs.py, run_special.py, t_*.py | experiments |
| results.txt | every connected graph with 3-6 vertices, max degree <= 3 (47 graphs, 4 port numberings each) |
| results_n7.txt | the same for 3-7 vertices (111 graphs, 3 port numberings each) |
| results_special.txt | Petersen, bridged cubic graphs, other named graphs |

## 2. Construction (Section 1 of the note)

Built independently and checked on J(K1), J(K2), J(C3), J(K4), J(Petersen):
sharing number 2; every feature on 2 or 4 tiles; tile sizes 2, 4, 6 (unused port) or 7; all
tiles distinct. The table "Pairs of tiles with a common feature" was compared pair by pair with
the built J(K4): 192 sharing pairs, 0 differences.

## 3. Raw brute force over game states (no structural facts)

| instance | tiles | result |
|---|---|---|
| J(one vertex, no edges) | 15 | SOLVABLE. Walk of 33 moves found after 712,507 states (0.2 s); accepted by my referee and by tiles.game.simulate. tiles.game.solve also says solvable. (Not covered by Theorem 5; reported as asked. It shows that the bound "at least 3 vertices" cannot be dropped to 1.) |
| J(single edge) | 30 | see below |

J(single edge), 30 tiles, expected "not solvable":

- Raw brute force (brute.cpp, memoised DFS): NOT FINISHED. Stopped at the 420 CPU-second limit
  after 2,413,821,952 state visits without finding a solution and without exhausting even the
  first start tile (brute_K2_raw.log). A first run with a 2 GB memo table was stopped by hand
  after about 8.5 CPU minutes, also without an answer (the machine was swapping). So: no
  solution found, but no proof of unsolvability at rule level.
- Rule-level SAT encoding (bmc.py, at most 68 moves, no Facts 1-3): NOT FINISHED, stopped after
  about 11.7 CPU minutes (bmc_K2.log). The same encoding decides J(K1) in 0.6 s (solvable).
- Structural method (Facts 1-3): J(single edge) has no feasible partner structure, hence it is
  not solvable if Facts 1-3 hold. This is the only confirmation I have for this instance.

Engine cross-checks: my brute force agrees with tiles.game.solve on 1500 random instances
(0 disagreements) and with my rule-level SAT encoding on 400 random instances (0 disagreements).

## 4. Structural exact method (Facts 1-3 only)

Validation of the method itself: on 1500 random small instances the SAT model agrees with plain
enumeration of all partner structures, and every brute-force-solvable instance is structurally
feasible (0 violations of Facts 1-3). 12 of the 1500 are feasible but not solvable, e.g. four
equal tiles {f0, f1}; this is expected, Facts 1-3 are necessary conditions only, and the note
uses them only in that direction.

Main experiment (results.txt, results_n7.txt). Prediction of the note: a feasible partner
structure exists <=> G has a Hamiltonian cycle; Section 4 walk always replays.

| set | graphs | Hamiltonian | non-Hamiltonian | rows | mismatches |
|---|---|---|---|---|---|
| connected, 3-6 vertices, max degree <= 3 | 47 | 16 | 31 | 188 | 0 |
| connected, 3-7 vertices, max degree <= 3 | 111 | 29 | 82 | 333 | 0 |
| random connected, 8-14 vertices, max degree <= 3 | 300 | 150 | 150 | 300 | 0 |

- Port numberings: sorted-neighbour order, random orders (ports 1..deg as in the note), and one
  "general" numbering per graph with arbitrary injective ports from {1,2,3} (more than the note
  claims). All agree.
- Walks: for every Hamiltonian graph with at most 7 vertices, every Hamiltonian cycle, both
  directions, every start vertex, one deterministic and one random Eulerian circuit. All walks
  were accepted by my referee (results files, column walks_ok). 72 of them, on C3, K4, K3,3,
  prism, Heawood and dodecahedron, were also replayed with tiles.game.simulate: 72/72 accepted.
- Second method without SAT (gadget_enum.py), all 47 graphs with 3-6 vertices: same answers,
  0 mismatches.
- My per-graph answers for the 111 atlas graphs equal the ones in
  evidence/tiles/both_reductions_structural.txt (0 differences).

Lemma 1 was compared with direct partner counting in 2,742,498 (vertex, state) combinations
(all internal states times all states of the external links at the vertex): 0 disagreements.

Minimum number of odd tiles in one gadget, over all 729 internal states (vertex of degree 3):
s_v = 0 -> 0;  s_v = 1 -> 2;  s_v = 2 -> 0;  s_v = 3 -> 2.  This is what Lemma 2 needs.

## 5. Petersen graph and bridged cubic graphs (results_special.txt)

| graph | n | Hamiltonian | feasible (SAT) | feasible (enumeration) |
|---|---|---|---|---|
| Petersen | 10 | no | no (17 cuts) | no |
| cubic with one bridge (two K4 with a subdivided edge, joined) | 10 | no | no | no |
| cubic with three bridges at a cut vertex | 16 | no | no | not run |
| flower snark J5 | 20 | no | no (104 cuts) | not run |
| K2,3 | 5 | no | no | no |
| K4, K3,3, prism, cube, Heawood | 4-14 | yes | yes | yes (Heawood not run) ; all walks replay |

## 6. Remarks on the text (no error, exposition only)

- Lemma 2, sentence "If m_ij = 1 then A_ij = B_ij = 1, so U_ij and W_ij both have degree 3:
  they are the two odd tiles." This silently uses that at most one m_ij equals 1 in the whole
  instance (two would give four odd tiles). True, but it should be said.
- Theorem 5 needs "at least 3 vertices" only because of the one-vertex graph (J(K1) is solvable,
  section 3) and because a single edge is not a cycle; the "only if" proof itself is written
  for |V| >= 2 and gives "not solvable" for the single edge, which is consistent.
- Section 5 ("U_ij and W_ij force A_ij = B_ij") is a heuristic sentence, not exact: with
  m_ij = 1 or with the two allowed odd tiles it can fail. It is not used in the proof.

## 7. What I did not verify

- The general proof for all graphs (only read, not machine-checked).
- Facts 1-3 themselves beyond reading them and the random cross-check above.
- The citation Garey-Johnson-Tarjan 1976 (not looked up here).
- The Section 6 claim about "87 random cubic Hamiltonian graphs with 6 to 50 vertices" (I ran
  my own, different sample instead).

## 8. Reproducing

    python3 t_basic.py; python3 t_crosscheck.py 1 1500; python3 run_graphs.py 6 results.txt 2
    python3 run_graphs.py 7 results_n7.txt 1; python3 gadget_enum.py 6; python3 run_special.py
    python3 t_table_random.py; python3 t_blackbox.py; python3 bmc.py selftest
    clang++ -O2 -std=c++17 -o brute_bin brute.cpp     (here /usr/bin/clang++ hung; I used
        /Library/Developer/CommandLineTools/usr/bin/clang++ -isysroot .../SDKs/MacOSX.sdk)
    python3 dump_inst.py; ./brute_bin inst_K1.txt 60 24; ./brute_bin inst_K2.txt 420 23

## 9. Bearing on the question "is Tiles polynomial?"

Nothing here supports a polynomial-time algorithm for teleport-free Tiles. All evidence I
produced is consistent with the note's NP-completeness claim for sharing number 2, which would
mean a polynomial algorithm exists only if P = NP. (Solvability WITH teleports is linear time,
by the paper's Theorem 4; that is not in dispute.)
