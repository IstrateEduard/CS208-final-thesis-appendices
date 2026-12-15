import TilesProof.IfJ

/-!
# Theorem 4: the reduction at sharing number 2 in one statement

`research/tiles/tiles_sharing2.md`, Theorem 4: TELEPORT-FREE TILES is NP-complete for sharing
number 2, even with every feature on 2 or 4 tiles and every tile with at most 7 features.
Hardness is by reduction from Hamiltonian cycle in graphs of maximum degree 3 (NP-complete by
Garey, Johnson and Tarjan 1976, cited, not formalized). Membership in NP is
`solvable_iff_certificate`, for every board.

This file bundles what Lean proves about the reduction `G ↦ J(G)`: its size (`boardJ_size`),
its parameters (`theorem4_params`) and its correctness (`theorem5`).
-/

namespace TilesProof

/-- `J(G)` has `15 n` tiles, each using only the features `0, ..., 27 n + n² - 1`. -/
theorem boardJ_size (G : Graph) :
    (boardJ G).length = 15 * G.n ∧ ∀ t, tile (boardJ G) t < 2 ^ (27 * G.n + G.n * G.n) := by
  refine ⟨length_boardJ G, fun t => Nat.lt_pow_two_of_testBit _ (fun f hf => ?_)⟩
  by_contra hb
  rw [Bool.not_eq_false, testBit_boardJ] at hb
  have := holdsJ_lt G hb
  unfold boundJ at this
  omega

/-- **Theorem 4, the reduction.** For a simple graph `G` with at least 2 vertices and maximum
degree at most 3: `J(G)` has `15 n` tiles over the features below `27 n + n²`; every feature is
on 0, 2 or 4 tiles; every tile has at most 7 features; any two tiles share at most 2 features
and some two share exactly 2 (sharing number 2); no two tiles are equal; and `J(G)` is
solvable without teleports if and only if `G` has a Hamiltonian cycle. -/
theorem theorem4_reduction (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) :
    ((boardJ G).length = 15 * G.n ∧ ∀ t, tile (boardJ G) t < 2 ^ (27 * G.n + G.n * G.n)) ∧
    (∀ f, holders (boardJ G) f = 0 ∨ holders (boardJ G) f = 2 ∨ holders (boardJ G) f = 4) ∧
    (∀ t, (featsJ G t).card ≤ 7) ∧
    (∀ t t', t ≠ t' → (featsJ G t ∩ featsJ G t').card ≤ 2) ∧
    (∃ t t', t ≠ t' ∧ (featsJ G t ∩ featsJ G t').card = 2) ∧
    (∀ t t', t < 15 * G.n → t' < 15 * G.n → t ≠ t' → tile (boardJ G) t ≠ tile (boardJ G) t') ∧
    (Solvable (boardJ G) ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem4_params G hG (by omega) hdeg
  exact ⟨boardJ_size G, h1, h2, h3, h4, h5, theorem5 G hG hn hdeg⟩

end TilesProof
