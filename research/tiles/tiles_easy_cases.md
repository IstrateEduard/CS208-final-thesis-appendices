# Tiles: two cases that ARE solvable in polynomial time

Draft v0.1, 19 November 2026. Companion to `tiles_np_complete.md` (same definitions; Facts 1-3
of that note are used).

**Status.** Statements and proofs written by an AI assistant (Claude). Both statements were
compared with exhaustive search on 20,000 random boards each (Section 4). **Not reviewed by
anyone yet, neither by AI referees nor by a human.** Theorems 7 and 8 were machine-checked in Lean on
9 December 2026 (`lean/TilesProof/TwoFeatures.lean`, `theorem7`; `FewestTeleports.lean`,
`theorem8_groups`), and so was the reduction behind Corollary 9 (`Corollaries.lean`,
`corollary9`, `corollary9_approx`); the NP-hardness it rests on is cited, and running times
are not formalized.

The hardness results say where the puzzle is hard. These two results say where it is easy.

**Theorem 7 (tiles with at most two features).** Suppose every tile has at most 2 features.
Ignore empty tiles, and let n_1 be the number of tiles with exactly one feature. The instance
is solvable without teleports if and only if one of the following holds:

* (a) there is no tile;
* (b) there are exactly two tiles and they are equal;
* (c) every feature is on an even number of tiles, n_1 is 0 or 2, the tiles are connected
  (any two tiles are linked by a chain of tiles in which consecutive tiles share a feature),
  and, if n_1 = 0, the tiles are not all equal.

This can be tested in linear time. Two equal tiles with two features have sharing number 2,
so this case is not covered by the sharing-number-1 theorem of Alberti et al.

**Theorem 8 (how many teleports are needed, sharing number at most 1).** Allow teleport
moves (a move to a tile that shares no live feature with the current one) and count them.
Suppose any two tiles share at most one feature and every feature is on an even number of
tiles. Split the non-empty tiles into connected groups (linked through shared features), and
for a group c let odd(c) be the number of its tiles that have an odd number of features. Then
the smallest number of teleports with which the board can be cleared is

    ( sum over the groups c of  max(1, odd(c) / 2) )  -  1

(and 0 if there is no non-empty tile). It can be computed in linear time.

For zero teleports this is the theorem of Alberti et al.: one group with at most two odd tiles.

**Corollary 9.** For sharing number 2 or more, computing the smallest number of teleports is
NP-hard, and no polynomial-time algorithm can approximate it within any factor unless
P = NP. (Deciding whether it is 0 is NP-complete by Theorem 4 of `tiles_sharing2.md`.)

So for the question "how many teleports do I need?" the picture is the same as for "do I
need any?": a formula at sharing number 1, NP-hard from sharing number 2 on.

## 1. A graph for Theorem 7

Let every tile have at most 2 features, with no empty tile. Define a multigraph Phi:

* vertices: the features, plus one extra vertex for every 1-feature tile;
* edges: the tiles. A tile {f, g} is an edge between f and g. A tile {f} is an edge between
  f and its own extra vertex.

The degree of a feature in Phi is the number of tiles it is on. Extra vertices have degree 1.
"The tiles are connected" means that Phi is connected (extra vertices included).

## 2. Proof of Theorem 7

**Only if.** Take a solution of an instance with at least one tile that is not of type (b).

*Claim: no move deletes two features.* A move that deletes two features is between two equal
tiles X = Y = {f, g} on which both features are live. A tile that the walk has already
entered or left has lost a feature. So this can only be the first move, from the start tile
to an untouched equal tile; after it both tiles are empty and the walk cannot move on. Then
there is no other tile (it could never be cleared), and the instance is of type (b).

So every move deletes exactly one feature. A 2-feature tile therefore takes part in exactly
two moves and a 1-feature tile in exactly one. In the graph P of used pairs (Fact 1), a
1-feature tile has degree 1 and a 2-feature tile has degree 2 (its two moves go to different
tiles, by Fact 1). At most two tiles have odd degree, and the number of odd-degree vertices
of a graph is even, so n_1 is 0 or 2. Every feature is on an even number of tiles (the
paper's parity argument: a move deletes a feature from two tiles or from none).

P is connected with all degrees at most 2, so it is a path or a cycle through all tiles,
and the walk runs along it. Consecutive tiles of the walk share the feature deleted between
them, so the tiles are connected. Finally, if n_1 = 0 and all tiles were equal, the first
move would go from the start tile to an untouched equal tile and delete two features,
against the claim. So (c) holds.

**If.** (a) and (b) are clear (in (b) one move clears both tiles). Assume (c). Phi is
connected, the extra vertices have degree 1 and all other vertices have even degree. So Phi
has an Eulerian trail: a closed one if n_1 = 0, and one that runs from one extra vertex to
the other if n_1 = 2. Write it as the sequence of its edges e_0, e_1, ..., e_{m-1} (these
are all the tiles, each once), and let w_i be the vertex at which the trail passes from
e_{i-1} to e_i. Each w_i is a feature. In the closed case let w_0 be the vertex at which it
passes from e_{m-1} back to e_0, and rotate the circuit so that e_0 and e_1 are not equal as
sets; this is possible because the tiles are not all equal. (In the closed case m >= 3: two
edges that form a closed trail are equal as sets.)

Play e_0, e_1, ..., e_{m-1}, and in the closed case one more move back to e_0.

*Move i (from e_{i-1} to e_i, 1 <= i <= m-1) deletes exactly w_i.* The tile e_i has not been
touched. The tile e_{i-1} contains w_i, and if i >= 2 its only other feature w_{i-1} was
deleted by move i-1. So for i >= 2 the only feature that is live on both is w_i. For i = 1:
if n_1 = 2 then e_0 = {w_1} is a 1-feature tile; if n_1 = 0 then e_0 and e_1 are different
sets, so they share only w_1. In all cases the move is standard and deletes exactly w_i.

*Closing move (closed case).* e_{m-1} = {w_{m-1}, w_0} has lost w_{m-1}, and e_0 = {w_0, w_1}
has lost w_1. So w_0 is the only feature live on both, and the move deletes it.

After these moves every tile has lost all its features. ∎

## 3. Proof of Theorem 8

Let G be the structure graph of the paper: the non-empty tiles and the features are the
vertices, and a tile is joined to each of its features. Every feature has even degree. The
connected groups of tiles are the components of G; odd(c) is the number of tile vertices of
odd degree in c, and it is even (count the edges of c from both sides).

Because two tiles share at most one feature, a standard move from X to Y deletes exactly
one feature f; say that it *uses* the edges Xf and Yf of G. An edge is used at most once
(a used edge is a deleted feature occurrence), and the board is clear when all edges are
used. Cut a play at its teleports into *runs* of standard moves. A run with at least one
move is a trail of G from a tile vertex to a tile vertex.

**Lower bound.** In a play that clears the board, the runs form a decomposition of the
edges of G into trails. Inside a component c, every tile of odd degree is an end of at least
one of these trails, and a trail has two ends, so c contains at least odd(c)/2 of the trails;
and at least one, because c has an edge. So there are at least
N = sum of max(1, odd(c)/2) non-empty runs, and at least N - 1 teleports between them.

**Upper bound.** We clear the board with N runs, each of which ends on a tile that is
empty at that moment. The move after such a run is a legal teleport to any tile we like,
because an empty tile shares no live feature with anything.

Let R be the graph of unused edges. Repeat until R has no edge:

1. Choose a component c of R that has an edge. If c has a tile of odd degree (in R), let S
   be such a tile; otherwise let S be any tile of c. Go to S (the very first time: start
   there; otherwise: teleport).
2. From S follow unused edges for as long as possible. Call this trail t. A trail can only
   get stuck at a vertex of odd degree other than its start, or at its start if the start
   has even degree. Features have even degree, so t ends on a tile E all of whose edges are
   now used: E = S if S had even degree, and otherwise E is another tile of odd degree.
3. Removing t changes the parity of S and E only (if they differ), and leaves E with no edge.
   Some components of c minus t may have no vertex of odd degree. Each of them is connected
   with all degrees even, so it has an Eulerian circuit, and it shares a vertex with t
   (c was connected). Insert these circuits into t at such shared vertices. The result t* is
   still a trail from S to E.
4. Play t* as a run. Each step X, f, Y of t* is a standard move that deletes exactly f: the
   edges Xf and Yf were unused, so f is live on X and on Y, and X and Y share no other
   feature. The run ends on E, which is now empty.

What is left of c after t* consists of components that each contain at least two tiles of
odd degree, and together they contain odd(c) - 2 of them if odd(c) >= 2, and nothing is left
if odd(c) is 0 or 2. So one run lowers the number N for the remaining board by exactly 1,
and after N runs nothing is left. That is N - 1 teleports. ∎

**Proof of Corollary 9.** With zero teleports the play is a teleport-free solution, so
deciding whether the minimum is 0 is the problem of Theorem 4. An algorithm that
approximates the minimum within a finite factor returns 0 exactly when the minimum is 0. ∎

## 4. Computer checks

| Check | Script and output | Result |
|---|---|---|
| Theorem 7 against exhaustive search over game states: random boards with at most 2 features per tile, 2 to 9 tiles, up to 5 features, many equal tiles | `tiles/experiments/easy_cases_check.py`, `evidence/tiles/easy_cases_check.txt` | 20,000 boards (7,939 solvable), 0 mismatches |
| Theorem 8 against a shortest-path search over game states (standard move costs 0, teleport costs 1): random boards with sharing number at most 1, 2 to 7 tiles | same | 20,000 boards (minimum 0, 1 or 2 teleports), 0 mismatches |

## 5. What is still open

* Tiles with at most 3 or at most 4 features each. The hard instances of the other two
  notes need tiles with 5 features (sharing number 4) or 7 features (sharing number 2).
  With 3 features per tile almost every tile is visited exactly once, so a solution is
  close to a Hamiltonian cycle through the tiles; which way this case goes is not known.
* Theorem 8 for boards in which some feature is on an odd number of tiles is not needed:
  such boards cannot be cleared at all (the paper's parity argument).
