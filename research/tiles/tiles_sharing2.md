# Teleport-free Tiles is NP-complete already for sharing number 2

Draft v0.2, 19 November 2026. Companion to `tiles_np_complete.md` (same problem, same
notation; Facts 1-3 of that note are used here).

**Status.** Proof written by an AI assistant (Claude). Supported by the computer checks of
Section 6 and read by three independent AI referees, who found no error (Section 7; their
wording fixes are included in this version). **Not yet checked by a human expert.**
Machine-checked in Lean on 8-9 December 2026 (`lean/`): the parameters of J(G), Theorem 5 in
both directions, and the remark on sharing number exactly s (`Corollaries.lean`,
`sharing_exactly`); the NP-hardness of Hamiltonian cycle is cited, not proved.

Alberti et al. (FUN 2026) prove that TELEPORT-FREE TILES is linear-time for sharing number 1
and ask for the complexity for arbitrary sharing number. `tiles_np_complete.md` shows
NP-completeness with sharing number 4. This note closes the gap.

**Theorem 4.** TELEPORT-FREE TILES is NP-complete for instances with sharing number 2. This
holds even if, in addition, every feature is on exactly 2 or 4 tiles and every tile has at
most 7 features.

**Corollary (dichotomy).** For instances with sharing number at most s, TELEPORT-FREE TILES
is solvable in linear time if s = 1 and NP-complete for every s >= 2.

(For s = 1: sharing number exactly 1 is the theorem of Alberti et al.; with sharing number 0
no two tiles share anything, so no move is possible and the instance is solvable only if all
tiles are empty. For s >= 2 the instances of Theorem 4 qualify. The problem is also
NP-complete for sharing number *exactly* s, for every s >= 3: in an instance of Theorem 4
take one private feature z_k, whose two tiles P_k and Z_k share nothing else, and put s - 1
extra copies of it on the same two tiles; by Proposition 6 of `tiles_np_complete.md` this
does not change the answer, and P_k, Z_k now share s features.)

Membership in NP is shown in `tiles_np_complete.md`. Hardness is by reduction from
HAMILTONIAN CYCLE in graphs of maximum degree 3 (NP-complete even for cubic planar
3-connected graphs: Garey, Johnson, Tarjan 1976), via Theorem 5.

**Theorem 5.** Let G be a simple graph with at least 3 vertices and maximum degree at most 3,
and let J(G) be the instance of Section 1. Then J(G) is solvable without teleports if and
only if G has a Hamiltonian cycle.

G need not be cubic or connected. The bound on the number of vertices cannot be dropped
entirely: for a single vertex, J(G) is one gadget and it is solvable.

## 1. The construction J(G)

Every vertex v of G gets a copy of the same gadget of 15 tiles. The gadget has three
*ports* 1, 2, 3. Number the edges at v by 1, 2, (3) in any fixed way; the k-th edge uses
port k. If v has fewer than 3 edges the remaining ports are unused.

Tiles of the gadget at v (the index v is omitted):

    P_1, P_2, P_3,   Q_1, Q_2, Q_3,   Z_1, Z_2, Z_3,
    U_12, U_13, U_23,   W_12, W_13, W_23.

Features. In all of the following, ij ranges over 12, 13, 23 (so i < j) and k over 1, 2, 3.

*Private features* (each on exactly the two tiles listed):

    h_k   : P_k, Q_k
    z_k   : P_k, Z_k            z'_k  : Q_k, Z_k
    pu_ij : P_i, U_ij           up_ij : U_ij, P_j
    qw_ij : Q_i, W_ij           wq_ij : W_ij, Q_j

*Internal links* (each on exactly the four tiles listed):

    al_ij : P_i, U_ij, W_ij, Q_j
    be_ij : U_ij, P_j, Q_i, W_ij

*External links.* For every edge e = uv of G, using port k at u and port m at v:

    x_e   : P_k(u), Q_k(u), P_m(v), Q_m(v)

So, for example, P_1 = {h_1, z_1, pu_12, al_12, pu_13, al_13} plus x_e if port 1 is used;
U_12 = {pu_12, up_12, al_12, be_12}; Z_1 = {z_1, z'_1}.

J(G) has 15|V| tiles; it is computable in linear time.

**Pairs of tiles with a common feature.** Directly from the lists:

| pair | common features |
|---|---|
| P_k, Q_k | h_k, and x_e if port k is used |
| P_k, Z_k  and  Q_k, Z_k | z_k, resp. z'_k |
| P_i, U_ij | pu_ij, al_ij |
| U_ij, P_j | up_ij, be_ij |
| Q_i, W_ij | qw_ij, be_ij |
| W_ij, Q_j | wq_ij, al_ij |
| U_ij, W_ij | al_ij, be_ij |
| P_i, W_ij;  P_i, Q_j;  U_ij, Q_j | al_ij only |
| U_ij, Q_i;  P_j, W_ij;  P_j, Q_i | be_ij only |
| a tile of port k of u and a tile of port m of v (P or Q each), e = uv using these ports | x_e only |

No other two tiles share a feature. Hence the sharing number is 2, every feature is on 2 or
4 tiles, and tiles have 2 (Z), 4 (U, W), 6 or 7 (P, Q) features (7 for both P_k and Q_k
exactly when port k is used; so 2, 4 and 7 if G is cubic). No two tiles are equal and no two
features are on the same set of tiles.

Notation: for two different ports k, m we write U_km and W_km for U_ij and W_ij with
i = min(k, m), j = max(k, m).

## 2. States of the links in a solution

Fix a teleport-free solution of J(G), with the graph P of used pairs and the partner maps
p_f of Facts 1-3. A link f is on four tiles, which p_f splits into two pairs. So each link is
in exactly one of three states:

* al_ij: **ride** (P_i with U_ij, W_ij with Q_j), or **a** (P_i with W_ij, U_ij with Q_j),
  or **b** (P_i with Q_j, U_ij with W_ij);
* be_ij: **ride** (U_ij with P_j, Q_i with W_ij), or **a** (U_ij with Q_i, P_j with W_ij),
  or **b** (U_ij with W_ij, P_j with Q_i);
* x_e (e = uv, ports k, m): **ride** (P_k(u) with Q_k(u), P_m(v) with Q_m(v)), or one of the
  two states in which both tiles of u are paired with tiles of v.

A link is *active* if it does not ride. Put A_ij = 1 if al_ij is active (else 0), B_ij = 1 if
be_ij is active, X_k = 1 if port k is used and its external link is active, and m_ij = 1 if
al_ij and be_ij are both in state b (then both pair U_ij with W_ij). Let s_v = X_1 + X_2 + X_3
at vertex v, and let H be the set of edges e with x_e active; so s_v = deg_H(v).

**Lemma 1 (degrees in P).** For the gadget at any vertex:

    deg(Z_k)  = 2
    deg(U_ij) = deg(W_ij) = 2 + A_ij + B_ij - m_ij
    deg(P_1) = 4 + X_1 + A_12 + A_13      deg(Q_1) = 4 + X_1 + B_12 + B_13
    deg(P_2) = 4 + X_2 + B_12 + A_23      deg(Q_2) = 4 + X_2 + A_12 + B_23
    deg(P_3) = 4 + X_3 + B_13 + B_23      deg(Q_3) = 4 + X_3 + A_13 + A_23

*Proof.* By Fact 3 the degree of a tile is the number of distinct partners over its
features. Z_k: partners P_k and Q_k. U_ij: the private features give P_i and P_j; al_ij gives
P_i (ride), Q_j (a) or W_ij (b); be_ij gives P_j (ride), Q_i (a) or W_ij (b). An active link
therefore adds a new partner, and the two new partners coincide exactly when both are W_ij.
W_ij is symmetric (private partners Q_i, Q_j). P_k: the private features give Q_k, Z_k and the
two tiles U_km (m != k, notation of Section 1): four distinct tiles. The internal link that P_k shares with U_km
gives U_km if it rides and otherwise W_km or Q_m; the external link gives Q_k if it rides
and otherwise a tile of another gadget. All these new partners are different tiles and none
of them is one of the four private partners. The link shared by P_k and U_km is al_km if
k < m and be_mk if m < k, which gives the three formulas for P; Q_k is symmetric, with W in
place of U, and the link shared by Q_k and W_km is be_km if k < m and al_mk if m < k. ∎

## 3. A solution gives a Hamiltonian cycle

**Lemma 2.** s_v is even for every vertex v.

*Proof.* Call a tile odd if its degree in P is odd; there are at most two odd tiles (Fact 1).
For the gadget at v let o_P be the number of odd tiles among P_1, P_2, P_3, U_12, U_13, U_23,
let o_Q be the number of odd tiles among Q_1, Q_2, Q_3, W_12, W_13, W_23, and let
mu = m_12 + m_13 + m_23. Adding the degree formulas of Lemma 1 modulo 2:

    deg(P_1) + deg(P_2) + deg(P_3) = s_v + sum over ij of (A_ij + B_ij)        (mod 2)
    deg(U_12) + deg(U_13) + deg(U_23) = sum over ij of (A_ij + B_ij) + mu      (mod 2)

so s_v = o_P + mu (mod 2), and in the same way s_v = o_Q + mu (mod 2).

If m_ij = 1 at some vertex then A_ij = B_ij = 1 there, so U_ij and W_ij both have degree 3:
they are the two odd tiles. A second merged pair, at this or any other vertex, would give
two further odd tiles; so mu = 1 at this vertex and mu = 0 elsewhere. Then o_P = o_Q = 1 = mu
at this vertex, so s_v is even there, and at every other vertex o_P = o_Q = mu = 0, so s is
even there too.

Otherwise mu = 0 at every vertex and s_v = o_P = o_Q (mod 2). If s_v were odd for some v,
the gadget at v would contain an odd tile on its P/U side and another one on its Q/W side;
these are then the only odd tiles, so s_w is even for every w != v. But the sum of all s_w
is 2|H|, which is even: contradiction. ∎

**Proof of Theorem 5, "only if".** Two tiles of different gadgets share a feature only if
it is an external link x_e, and a move between them deletes x_e, so they are partners for
x_e and e is active (G has no loops, so the two ends of e are different gadgets). Hence the
pairs of P between the gadgets of u and v exist only when uv is in H. P is connected and contains all tiles (no tile is empty), and |V| >= 2, so the
graph (V, H) is connected and s_v >= 1 for all v. By Lemma 2, s_v >= 2, and s_v <= 3, so
s_v = 2. Thus H is a connected 2-regular spanning subgraph of the simple graph G: a
Hamiltonian cycle. ∎

## 4. A Hamiltonian cycle gives a solution

Let v_1, ..., v_n (n >= 3) be a Hamiltonian cycle of G (indices modulo n). At v_t let a_t be
the port of the edge to v_{t-1} and b_t the port of the edge to v_{t+1}. Since n >= 3 and G is
simple, v_{t-1} != v_{t+1}, so a_t != b_t. Let i = min(a_t, b_t), j = max(a_t, b_t), and write
U^t, W^t for the tiles U_ij, W_ij of the gadget at v_t.

**The plan.** Choose a pairing of its tiles for every feature. A private feature has only
one possible pair. For the links:

* external links of cycle edges: P_{b_t}(v_t) with P_{a_{t+1}}(v_{t+1}), and Q_{b_t}(v_t) with
  Q_{a_{t+1}}(v_{t+1});  external links of all other edges ride;
* at v_t, with i, j as above: al_ij in state a (P_i with W_ij, U_ij with Q_j) and be_ij in
  state a (U_ij with Q_i, P_j with W_ij); the other four internal links ride.

Let PL be the set of all pairs of this plan, and for a pair e in PL let its *label* L(e) be
the set of features whose plan contains e. L(e) is never empty.

**The walk.**

1. *First lap.* Start on P_{a_1}(v_1). For t = 1, ..., n in turn do
   P_{a_t}(v_t) -> W^t -> P_{b_t}(v_t) -> P_{a_{t+1}}(v_{t+1}).
   The lap ends on P_{a_1}(v_1), where it started.
2. *The rest.* From there follow any Eulerian circuit of the graph formed by the pairs of PL
   not used in the first lap.

**Lemma 3 (the rest is Eulerian).** All pairs of the first lap are different pairs of PL, and
the remaining pairs of PL form a connected graph on all tiles in which every degree is even.

*Proof.* The pairs P_iW_ij (label al_ij), P_jW_ij (label be_ij) and the P-P pairs of cycle
edges are in PL by the plan, and the lap uses each once. The degree of a tile in PL is, by
definition, the number of its distinct plan partners, and the computation in the proof of
Lemma 1 applies word for word: at v_t the ports a_t, b_t have
X = 1 and exactly one active internal link each, so deg = 6; the third port has deg = 4;
U^t, W^t have degree 4; all other U, W and all Z have degree 2. So all degrees in PL are
even; the lap is a closed walk, so removing it keeps them even. Connectivity: after
removing the lap, every gadget still has all its private pairs, and these connect its 15
tiles (the cycle P_1 U_12 P_2 U_23 P_3 U_13, the cycle Q_1 W_12 Q_2 W_23 Q_3 W_13, the pairs
P_kQ_k, and Z_k attached to P_k and Q_k). Consecutive gadgets are still joined by the pair
Q_{b_t}(v_t) Q_{a_{t+1}}(v_{t+1}). ∎

**Lemma 4 (every move deletes exactly its label).** In the walk above, each move along a
pair e of PL is a standard move that deletes exactly the features of L(e).

*Proof.* By induction on the moves. Suppose all earlier moves deleted exactly their labels,
and the walk now uses e = {X, Y}.

(i) Every f in L(e) is still on X and on Y: an earlier move deleted f from X only if f was
in its label, i.e. only if that move was along the pair of f's plan that contains X, which
is e itself; and e has not been used before.

(ii) No other feature g is on both X and Y. Such a g would be a common feature of X and Y
whose plan does not contain e. By the table of Section 1, X and Y then share exactly two
features and {X, Y} is one of the pairs

    P_kQ_k (h_k, x_e),   P_iU_ij (pu_ij, al_ij),   U_ijP_j (up_ij, be_ij),
    Q_iW_ij (qw_ij, be_ij),   W_ijQ_j (wq_ij, al_ij),   U_ijW_ij (al_ij, be_ij).

U_ijW_ij is not in PL. In the other five cases e is the plan pair of the private feature and
g is a link that is active in the plan (if it rides, e is in its plan). An active link
has been deleted from at least one of the two tiles X, Y during the first lap: x_e of a
cycle edge was deleted
from its two P-tiles, and at v_t the links al_ij and be_ij were deleted from P_i, W_ij and
from P_j, W_ij respectively; each of the five pairs contains a P-tile or W_ij from which the
link was deleted. (For the moves of the first lap itself, the two tiles share exactly one
feature, so (ii) is vacuous.) Since the first lap is completed before any of these five
kinds of pairs is used, g is no longer on both X and Y.

So the move deletes exactly L(e), which is non-empty. ∎

**Proof of Theorem 5, "if".** By Lemma 3 the walk exists and uses every pair of PL exactly
once; by Lemma 4 every move is standard and deletes its label. Every feature f on a tile X
is in the label of the plan pair {X, p_f(X)}, so it is deleted from X. The board is empty. ∎

## 5. Why the gadget is the way it is

A link that can either "ride" on a forced move or create two new moves changes the parity
of four tiles at once. With sharing number 2 a forced pair can host only one link, so the
three ports of a vertex need three different forced pairs P_kQ_k, and their parities have
to be tied together. The internal links al_ij, be_ij do that: if U_ij (equivalently W_ij)
has even degree then A_ij = B_ij and the pair is not merged, and then P_k and Q_k both read
X_k = (sum of the two internal pairs at port k), which gives X_1 + X_2 + X_3 = 0 (mod 2) and
nothing else. The tiles Z_k only fix the parity of P_k and Q_k. (This paragraph is
motivation; the proof is Lemma 2, which also handles tiles of odd degree.)

## 6. Computer checks

Code in `tiles/`, outputs in `evidence/tiles/`.

| Check | Script | Result |
|---|---|---|
| "If" direction. First lap, then a random Eulerian circuit of the remaining planned pairs, replayed by the referee; 12 named graphs and 300 random Hamiltonian graphs of maximum degree 3 with 5 to 200 vertices, 5 walks each (cycle rotated and reversed at random) | `tiles/experiments/share2_if_direction.py` | 312 graphs, 1,560 walks, all accepted (`share2_if_direction.txt`) |
| Both directions on 234 graphs: every connected graph with 3 to 7 vertices and maximum degree 3 (111), 12 named cubic graphs (Petersen, Heawood, Pappus, dodecahedron, ...), all connected cubic graphs on 8, 10 and 12 vertices (5, 19 and 85, found by sampling), two cubic graphs with a bridge. "Only if" is tested by proving with a SAT solver that no choice of pairings for the features passes the parity and connectivity conditions of Facts 1-3 | `tiles/experiments/both_reductions_structural.py` | 142 Hamiltonian, 92 non-Hamiltonian, 0 mismatches (`both_reductions_structural.txt`) |
| The solvers built on Facts 1-3 agree with brute force over game states on 20,000 random instances (sharing numbers 0 to 9) | `tiles/experiments/solver_crosscheck.py` | 0 disagreements (`solver_crosscheck_20000.txt`) |
| Game-level test of the gadget's parity behaviour: one gadget attached to a small stub whose two extra one-feature tiles force the ends of the walk to lie outside the gadget | `tiles/experiments/share2_gadget_stub.py` | 14 cases (every set of attached ports, with and without the parity-flipping tile), 0 contradicting the prediction. 10 cases were decided by search with reachability and dead-end pruning only, among them the three cases in which the stub asks for exactly one active port (about 95 million states each, exhausted: not solvable). The other 4 (stub asks for an odd number of active ports, 2 or 3 ports attached) were exhausted only with the local parity rule (`share2_gadget_stub.txt`). The whole instance J(single edge) stayed undecided after 15 CPU-minutes at either prune level (`share2_small_instances_cbrute.txt`) |

**Limit of these checks.** For this construction the "only if" direction is confirmed by
computer only through the conditions of Facts 1-3 (each feature pairs up its tiles; the used
pairs form a connected graph with at most two tiles of odd degree). The program enumerates
all states of all features, so it does not assume Lemmas 1 and 2, but it does assume
Facts 1-3. A search over raw game states on the smallest non-Hamiltonian case, J(single
edge) with 30 tiles, did not finish (an independent reviewer stopped a C++ search after
2.4 billion states; `tiles/bruteforce.cpp` was stopped after 15 CPU-minutes). The stub
experiment in the last row is the rules-only substitute: it tests, on 19 or 20 tiles, the
one statement of Lemma 2 that the reduction needs, namely that a gadget without an end of
the walk inside it cannot have an odd number of active ports.

## 7. Independent review (19 November 2026)

Three AI agents, each given the task of finding errors, reviewed v0.1 of this note. Reports
and their own code are in `research/tiles/verification/share2/`.

| Reviewer | Scope | Outcome |
|---|---|---|
| "only if" referee (`referee_only_if.md`) | Sections 1-3 | No error. Own builder reproduces the table of Section 1 on 15 graphs; Lemma 1 confirmed on all 46,656 configurations of a gadget; own SAT and non-SAT searches on 246 graph runs (173 non-Hamiltonian) agree with Hamiltonicity; wording fixes only |
| "if" referee (`referee_if.md`) | Section 4, Theorem 4, Corollary | No error. Own referee and own plan builder; about 49,000 instances over all 12 port patterns; 11,300 random Eulerian circuits from own generators, all accepted; wording fixes only |
| independent reimplementation (`independent/REPORT.md`) | whole construction, written from the text without reading `tiles/` | No error. 422 graphs, 0 mismatches; Lemma 1 on 2.7 million (vertex, state) combinations |

Open items they listed, all still open: no human has read the proof; the rules-only search
on J(single edge) did not finish (see above); none of them read the Garey-Johnson-Tarjan
paper itself (only its bibliographic record and abstract).

## References

* A. G. Alberti, F. Chierichetti, M. Giacchini, D. Muscillo, A. Panconesi, E. Tani. Man, These
  New York Times Games Are Hard! A Computational Perspective. FUN 2026, LIPIcs volume 366,
  pages 2:1-2:23, 2026. doi:10.4230/LIPIcs.FUN.2026.2. Full version: arXiv:2509.10846.
* M. R. Garey, D. S. Johnson, R. E. Tarjan. The planar Hamiltonian circuit problem is
  NP-complete. SIAM Journal on Computing 5(4):704-714, 1976. doi:10.1137/0205049.

(Bibliographic records retrieved from DataCite and Crossref on 19 November 2026; see
`research/tiles/novelty_check.md`. Verify against the publisher pages before external use.)
