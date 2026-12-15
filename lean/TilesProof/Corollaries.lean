import TilesProof.FewestTeleports
import TilesProof.Theorem4
import TilesProof.Twins
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two corollaries: the fewest teleports at sharing number 2, and sharing number exactly s

* **Corollary 9 of `research/tiles/tiles_easy_cases.md`.** For J(G), the board of the
  sharing-2 note, the fewest teleports is 0 exactly when G has a Hamiltonian cycle
  (`corollary9`). Any number within a factor `c` of the fewest teleports is 0 exactly then too
  (`corollary9_approx`). So computing the fewest teleports, or approximating it within any
  factor, decides Hamiltonian cycle in graphs of maximum degree 3. That this problem is
  NP-complete (Garey, Johnson and Tarjan 1976) is cited, not proved.
* **Sharing number exactly s** (`research/tiles/tiles_sharing2.md`, the remark after the
  Corollary). Adding `s - 2` copies of feature 9 of J(G) (it is on tiles 0 and 9) to the tiles
  that carry it gives a board with sharing number exactly `s` that is solvable without
  teleports iff G has a Hamiltonian cycle (`sharing_exactly`). The copies do not change the
  answer by Proposition 6 (`solvable_eraseFeat_iff`). The note pads a private feature with
  `s - 1` copies; any feature shared by two tiles that share 2 features works with `s - 2`.
-/

namespace TilesProof

open Classical

/-! ## Corollary 9 -/

/-- The fewest teleports with which the board can be cleared (0 if it cannot be cleared). -/
noncomputable def minTeleports (b : Board) : ℕ :=
  if h : ∃ k, SolvableWith b k then Nat.find h else 0

theorem exists_solvableWith {b : Board} (h : SolvableT b) : ∃ k, SolvableWith b k := by
  obtain ⟨x, k, b', hp, hc⟩ := h
  exact ⟨k, x, k, b', le_refl k, hp, hc⟩

theorem minTeleports_spec {b : Board} (h : SolvableT b) :
    SolvableWith b (minTeleports b) ∧ ∀ k, SolvableWith b k → minTeleports b ≤ k := by
  have he := exists_solvableWith h
  unfold minTeleports
  rw [dif_pos he]
  exact ⟨Nat.find_spec he, fun k hk => Nat.find_min' he hk⟩

theorem minTeleports_eq_zero_iff {b : Board} (h : SolvableT b) :
    minTeleports b = 0 ↔ Solvable b := by
  rw [solvable_iff_zero_teleports]
  obtain ⟨h1, h2⟩ := minTeleports_spec h
  constructor
  · intro h0
    rw [h0] at h1
    exact h1
  · intro hs
    have := h2 0 hs
    omega

/-- At sharing number 1 the fewest teleports is given by Theorem 8. -/
theorem minTeleports_share1 {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0) :
    minTeleports b = groupSum b - 1 := by
  have hT : SolvableT b := ((theorem4_teleports b).1).mpr heven
  obtain ⟨h1, h2⟩ := minTeleports_spec hT
  obtain ⟨h3, h4⟩ := theorem8_groups_min hsh heven
  have := h2 _ h3
  have := h4 _ h1
  omega

theorem even_boardJ (G : Graph) (hG : G.Simple) (hn : 1 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) : ∀ f, holders (boardJ G) f % 2 = 0 := fun f => by
  rcases (theorem4_params G hG hn hdeg).1 f with h | h | h <;> omega

/-- **Corollary 9, the reduction.** With teleports allowed J(G) can always be cleared, and the
fewest teleports needed is 0 exactly when G has a Hamiltonian cycle. -/
theorem corollary9 (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) :
    SolvableT (boardJ G) ∧
      (minTeleports (boardJ G) = 0 ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest) := by
  have hT : SolvableT (boardJ G) :=
    ((theorem4_teleports _).1).mpr (even_boardJ G hG (by omega) hdeg)
  exact ⟨hT, (minTeleports_eq_zero_iff hT).trans (theorem5 G hG hn hdeg)⟩

/-- **Corollary 9, no approximation.** A number `A` with `min ≤ A ≤ c · min`, where `min` is
the fewest teleports for J(G), is 0 exactly when G has a Hamiltonian cycle. -/
theorem corollary9_approx (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) {c A : ℕ} (hlo : minTeleports (boardJ G) ≤ A)
    (hhi : A ≤ c * minTeleports (boardJ G)) :
    A = 0 ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest := by
  rw [← (corollary9 G hG hn hdeg).2]
  constructor
  · intro h
    clear hhi
    omega
  · intro h
    rw [h, Nat.mul_zero] at hhi
    omega

/-! ## Copies of a feature -/

theorem tile_map' (φ : ℕ → ℕ) (h0 : φ 0 = 0) :
    ∀ (b : Board) (i : ℕ), tile (b.map φ) i = φ (tile b i)
  | [], i => by rw [List.map_nil, tile_nil, h0]
  | t :: ts, 0 => by rw [List.map_cons, tile_cons_zero, tile_cons_zero]
  | t :: ts, i + 1 => by
    rw [List.map_cons, tile_cons_succ, tile_cons_succ]
    exact tile_map' φ h0 ts i

/-- Add feature `g` to every tile that has feature `z`. -/
def addTwin (z g : ℕ) (b : Board) : Board :=
  b.map (fun t => if t.testBit z then t ||| bit g else t)

theorem length_addTwin (z g : ℕ) (b : Board) : (addTwin z g b).length = b.length := by
  simp [addTwin]

theorem testBit_addTwin (z g : ℕ) (b : Board) (t f : ℕ) :
    (tile (addTwin z g b) t).testBit f =
      ((tile b t).testBit f || (decide (f = g) && (tile b t).testBit z)) := by
  unfold addTwin
  rw [tile_map' _ (by simp)]
  by_cases hz : (tile b t).testBit z = true
  · rw [if_pos hz, Nat.testBit_lor, bit, Nat.testBit_two_pow, hz]
    by_cases hfg : f = g
    · subst hfg
      simp
    · simp [hfg, Ne.symm hfg]
  · rw [if_neg hz]
    simp only [Bool.not_eq_true] at hz
    simp [hz]

/-- A new feature on exactly the tiles of an old one changes nothing (Proposition 6). -/
theorem solvable_addTwin {b : Board} {z g : ℕ} (hzg : z ≠ g)
    (hfresh : ∀ t, (tile b t).testBit g = false) :
    Solvable (addTwin z g b) ↔ Solvable b := by
  have htw : Twins (addTwin z g b) z g := by
    intro t
    rw [testBit_addTwin, testBit_addTwin, hfresh t]
    simp [hzg]
  have herase : eraseFeat g (addTwin z g b) = b := by
    apply board_ext
    · rw [length_eraseFeat, length_addTwin]
    · intro i
      apply Nat.eq_of_testBit_eq
      intro f
      rw [tile_eraseFeat, testBit_clr, testBit_addTwin]
      by_cases hfg : f = g
      · subst hfg
        rw [hfresh i]
        simp
      · simp [hfg]
  rw [← solvable_eraseFeat_iff hzg htw, herase]

/-- `m` copies of feature `z`, as the features `N, …, N + m - 1`, added to every tile that has
`z`. -/
def pad (z N : ℕ) : ℕ → Board → Board
  | 0, b => b
  | m + 1, b => addTwin z (N + m) (pad z N m b)

theorem length_pad (z N : ℕ) (b : Board) : ∀ m, (pad z N m b).length = b.length
  | 0 => rfl
  | m + 1 => by rw [pad, length_addTwin, length_pad z N b m]

theorem testBit_pad (z N : ℕ) (hz : z < N) (b : Board) (t f : ℕ) : ∀ m,
    (tile (pad z N m b) t).testBit f =
      ((tile b t).testBit f || (decide (N ≤ f ∧ f < N + m) && (tile b t).testBit z))
  | 0 => by
    have h : ¬(N ≤ f ∧ f < N + 0) := by omega
    rw [decide_eq_false h, Bool.false_and, Bool.or_false]
    rfl
  | m + 1 => by
    rw [pad, testBit_addTwin, testBit_pad z N hz b t f m, testBit_pad z N hz b t z m]
    have hzN : ¬(N ≤ z ∧ z < N + m) := by omega
    rw [decide_eq_false hzN, Bool.false_and, Bool.or_false]
    by_cases h1 : N ≤ f ∧ f < N + m
    · have h2 : N ≤ f ∧ f < N + (m + 1) := by omega
      have h3 : f ≠ N + m := by omega
      rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3]
      simp
    · by_cases h3 : f = N + m
      · have h2 : N ≤ f ∧ f < N + (m + 1) := by omega
        rw [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3]
        simp
      · have h2 : ¬(N ≤ f ∧ f < N + (m + 1)) := by omega
        rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3]
        simp

theorem solvable_pad {b : Board} {z N : ℕ} (hz : z < N)
    (hb : ∀ t f, (tile b t).testBit f = true → f < N) :
    ∀ m, Solvable (pad z N m b) ↔ Solvable b
  | 0 => Iff.rfl
  | m + 1 => by
    have hfresh : ∀ t, (tile (pad z N m b) t).testBit (N + m) = false := by
      intro t
      rw [testBit_pad z N hz b t (N + m) m]
      have h1 : (tile b t).testBit (N + m) = false := by
        cases h : (tile b t).testBit (N + m)
        · rfl
        · have := hb t _ h
          omega
      have h2 : ¬(N ≤ N + m ∧ N + m < N + m) := by omega
      rw [h1, decide_eq_false h2, Bool.false_and, Bool.or_false]
    rw [pad, solvable_addTwin (by omega) hfresh]
    exact solvable_pad hz hb m

/-- Two tiles that both had `z` share the `m` copies as well; other pairs share what they
shared before. -/
theorem inter_pad {b : Board} {z N : ℕ} (hz : z < N)
    (hb : ∀ t f, (tile b t).testBit f = true → f < N) (m X Y : ℕ) :
    featSet (pad z N m b) X ∩ featSet (pad z N m b) Y =
      featSet b X ∩ featSet b Y ∪
        (if z ∈ featSet b X ∩ featSet b Y then Finset.Ico N (N + m) else ∅) := by
  ext f
  rw [Finset.mem_inter, mem_featSet, mem_featSet, testBit_pad z N hz b X f m,
    testBit_pad z N hz b Y f m, Finset.mem_union, Finset.mem_inter, mem_featSet, mem_featSet]
  by_cases hR : N ≤ f ∧ f < N + m
  · have hXf : (tile b X).testBit f = false := by
      cases h : (tile b X).testBit f
      · rfl
      · have := hb X f h
        omega
    have hYf : (tile b Y).testBit f = false := by
      cases h : (tile b Y).testBit f
      · rfl
      · have := hb Y f h
        omega
    rw [hXf, hYf, decide_eq_true hR]
    simp only [Bool.false_or, Bool.true_and, Bool.false_eq_true, and_self, false_or]
    split_ifs with hzI
    · rw [Finset.mem_inter, mem_featSet, mem_featSet] at hzI
      simp only [Finset.mem_Ico]
      exact ⟨fun _ => hR, fun _ => hzI⟩
    · rw [Finset.mem_inter, mem_featSet, mem_featSet] at hzI
      simp only [Finset.notMem_empty, iff_false]
      exact hzI
  · rw [decide_eq_false hR]
    simp only [Bool.false_and, Bool.or_false]
    have hnot : f ∉ (if z ∈ featSet b X ∩ featSet b Y then Finset.Ico N (N + m) else ∅) := by
      split_ifs
      · rw [Finset.mem_Ico]
        exact hR
      · exact Finset.notMem_empty f
    simp only [hnot, or_false]

theorem card_inter_pad {b : Board} {z N : ℕ} (hz : z < N)
    (hb : ∀ t f, (tile b t).testBit f = true → f < N) (m X Y : ℕ) :
    (featSet (pad z N m b) X ∩ featSet (pad z N m b) Y).card =
      (featSet b X ∩ featSet b Y).card + (if z ∈ featSet b X ∩ featSet b Y then m else 0) := by
  rw [inter_pad hz hb]
  split_ifs with hzI
  · rw [Finset.card_union_of_disjoint, Nat.card_Ico, Nat.add_sub_cancel_left]
    rw [Finset.disjoint_left]
    intro f hf hf'
    rw [Finset.mem_inter, mem_featSet] at hf
    rw [Finset.mem_Ico] at hf'
    have := hb X f hf.1
    omega
  · rw [Finset.union_empty, Nat.add_zero]

/-! ## Sharing number exactly s -/

theorem featSet_boardJ (G : Graph) (t : ℕ) : featSet (boardJ G) t = featsJ G t := by
  ext f
  rw [mem_featSet, mem_featsJ]

theorem feat_lt_boundJ (G : Graph) {t f : ℕ} (h : (tile (boardJ G) t).testBit f = true) :
    f < 27 * G.n + G.n * G.n := by
  rw [testBit_boardJ] at h
  exact holdsJ_lt G h

/-- Feature 9 of J(G) (`pu_0` of the note) is on tiles 0 and 9. -/
theorem nine_mem (G : Graph) (hn : 1 ≤ G.n) :
    9 ∈ featSet (boardJ G) 0 ∩ featSet (boardJ G) 9 := by
  rw [Finset.mem_inter, mem_featSet, mem_featSet, testBit_boardJ, testBit_boardJ]
  have e := holdsJ_int G (t := 0) (v := 0) (c := 9) (by omega) (by omega) (by omega)
  have e' := holdsJ_int G (t := 9) (v := 0) (c := 9) (by omega) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at e e'
  rw [e, e']
  decide

/-- J(G) with `s - 2` more copies of feature 9, numbered from `27n + n²` on. -/
def boardJs (G : Graph) (s : ℕ) : Board := pad 9 (27 * G.n + G.n * G.n) (s - 2) (boardJ G)

/-- **Sharing number exactly s, for every s ≥ 2.** For a simple graph G with at least 2
vertices and maximum degree at most 3, the board `boardJs G s` has `15n` tiles using only the
features below `27n + n² + s`, any two of its tiles share at most `s` features, tiles 0 and 9
share exactly `s`, and it is solvable without teleports iff G has a Hamiltonian cycle. -/
theorem sharing_exactly (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (s : ℕ) (hs : 2 ≤ s) :
    (boardJs G s).length = 15 * G.n ∧
    (∀ t, tile (boardJs G s) t < 2 ^ (27 * G.n + G.n * G.n + s)) ∧
    (∀ t t', t ≠ t' → (featSet (boardJs G s) t ∩ featSet (boardJs G s) t').card ≤ s) ∧
    (featSet (boardJs G s) 0 ∩ featSet (boardJs G s) 9).card = s ∧
    (Solvable (boardJs G s) ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest) := by
  have hz : 9 < 27 * G.n + G.n * G.n := by omega
  have hb : ∀ t f, (tile (boardJ G) t).testBit f = true → f < 27 * G.n + G.n * G.n :=
    fun t f h => feat_lt_boundJ G h
  obtain ⟨_, _, hshare, _, _⟩ := theorem4_params G hG (by omega) hdeg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold boardJs
    rw [length_pad, (boardJ_size G).1]
  · intro t
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    unfold boardJs
    rw [testBit_pad 9 _ hz _ t i (s - 2)]
    have h1 : (tile (boardJ G) t).testBit i = false := by
      cases h : (tile (boardJ G) t).testBit i
      · rfl
      · have := hb t i h
        omega
    have h2 : ¬(27 * G.n + G.n * G.n ≤ i ∧ i < 27 * G.n + G.n * G.n + (s - 2)) := by omega
    rw [h1, decide_eq_false h2]
    rfl
  · intro t t' htt'
    unfold boardJs
    rw [card_inter_pad hz hb]
    have := hshare t t' htt'
    rw [← featSet_boardJ, ← featSet_boardJ] at this
    split_ifs <;> omega
  · unfold boardJs
    rw [card_inter_pad hz hb, if_pos (nine_mem G (by omega)), featSet_boardJ, featSet_boardJ,
      card_inter_featsJ_PU G (by omega)]
    omega
  · unfold boardJs
    rw [solvable_pad hz hb]
    exact theorem5 G hG hn hdeg

end TilesProof
