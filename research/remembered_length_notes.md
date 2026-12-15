# Remembered Length: working notes (18 November 2026)

Status: with shaded cells, a one-step argument has been checked against the engine code (item 1 below);
without shaded cells the question is open and not started.

Rules as checked by the puzz.link engine (`references/pzprjs_excerpts/country.js`, the
`remlen` parts): the loop passes through every unshaded cell; it does not branch or cross;
each time it leaves a region that carries a number, its visit to the next region has exactly
that many cells. The engine walks the finished loop in both directions and accepts it if at
least one direction has no violation, so the drawn loop itself has no direction.

Two different questions hide under the name:

1. **Shaded cells allowed.** ASP-completeness follows in one step from Theorem 4.10 of the
   MIT paper ("Finding Hamiltonian cycles on an undirected max-degree-3 grid graph is
   ASP-complete"; by their Definition 4.1 a grid graph is an induced subgraph of the square
   lattice). Reduction: take the bounding rectangle of the grid graph, shade every cell that
   is not a vertex, draw no region borders and write no numbers. The solutions of this board
   are exactly the Hamiltonian cycles of the graph, as sets of segments, so the bijection is
   the identity.
   Checked in the engine source on 18 November 2026 (`references/pzprjs_excerpts/`):
   - shaded cells exist in this genre (`country.js`, edit mode "empty", `decodeEmpty` /
     `encodeEmpty` for `remlen`) and cannot carry a line (`noLP` returns `isEmpty()`);
   - "every cell must be visited" skips shaded cells (`Answer.js`, `checkAllCell` skips cells
     with `ques === 7`);
   - with no numbered region the remembered-length check finds no violation in either
     direction (`country.js`, `checkRememberedLength` / `walkLine`), so every loop through
     all unshaded cells is accepted, and the answer is the undirected set of segments.
   Status: argument checked against the code by Claude; not yet written up as a proof, and
   not reviewed by anyone else. The source paper uses the same construction for
   NP-completeness and does not draw this conclusion.
2. **No shaded cells** (the version the paper calls generalized). The published tiles are
   four 13 x 13 tiles whose large "ocean" region is covered in many ways. This is the hard
   case and the stretch goal of the project.
