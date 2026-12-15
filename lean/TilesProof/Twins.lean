import TilesProof.NP

/-!
# Proposition 6: twin features

`research/tiles/tiles_np_complete.md`, Proposition 6: if two features `f ≠ g` are on exactly
the same tiles, removing `g` from every tile does not change whether the board can be cleared
without teleports (`solvable_eraseFeat_iff`).

The proof follows the note: along any play, `f` stays on a tile exactly when `g` does
(`Twins.move`), so a move deletes something in the original board iff it deletes something after
`g` has been removed (`common_eraseFeat_ne_zero`), and one board ends empty iff the other does
(`cleared_eraseFeat`). In Lean this becomes: the checker gives the same answer on both boards,
for every start tile and every list of moves (`checkPlay_eraseFeat`).
-/

namespace TilesProof

/-- Remove feature `g` from a tile. -/
def clr (g t : ℕ) : ℕ := if t.testBit g then t ^^^ bit g else t

/-- Remove feature `g` from every tile. -/
def eraseFeat (g : ℕ) (b : Board) : Board := b.map (clr g)

/-- Features `f` and `g` are on exactly the same tiles. -/
def Twins (b : Board) (f g : ℕ) : Prop := ∀ t, (tile b t).testBit f = (tile b t).testBit g

theorem testBit_clr (g t h : ℕ) : (clr g t).testBit h = (t.testBit h && !decide (h = g)) := by
  unfold clr
  split_ifs with hg
  · rw [Nat.testBit_xor, testBit_bit]
    by_cases hh : h = g
    · subst hh; simp [hg]
    · simp [hh, Ne.symm hh]
  · by_cases hh : h = g
    · subst hh; simp [hg]
    · simp [hh]

theorem clr_zero (g : ℕ) : clr g 0 = 0 := by simp [clr]

theorem tile_eraseFeat (g : ℕ) : ∀ (b : Board) (i : ℕ), tile (eraseFeat g b) i = clr g (tile b i)
  | [], i => by simp [eraseFeat, clr_zero]
  | t :: ts, 0 => by simp [eraseFeat]
  | t :: ts, i + 1 => by
    have := tile_eraseFeat g ts i
    simp only [eraseFeat, List.map_cons, tile_cons_succ] at this ⊢
    exact this

theorem length_eraseFeat (g : ℕ) (b : Board) : (eraseFeat g b).length = b.length := by
  simp [eraseFeat]

/-- Two boards with the same number of tiles and the same tiles are equal. -/
theorem board_ext : ∀ {b₁ b₂ : Board}, b₁.length = b₂.length →
    (∀ i, tile b₁ i = tile b₂ i) → b₁ = b₂
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | t :: ts, u :: us, hl, h => by
    have h0 := h 0
    simp only [tile_cons_zero] at h0
    rw [h0, board_ext (b₁ := ts) (b₂ := us) (by simpa using hl)
      (fun i => by simpa using h (i + 1))]

theorem common_eraseFeat (g : ℕ) (b : Board) (x y : ℕ) :
    common (eraseFeat g b) x y = clr g (common b x y) := by
  apply Nat.eq_of_testBit_eq
  intro h
  simp only [common, Nat.testBit_land, tile_eraseFeat, testBit_clr]
  cases (tile b x).testBit h <;> cases (tile b y).testBit h <;> cases decide (h = g) <;> rfl

/-- Removing `g` commutes with a move. -/
theorem move_eraseFeat (g : ℕ) (b : Board) (x y : ℕ) :
    move (eraseFeat g b) x y = eraseFeat g (move b x y) := by
  apply board_ext (by simp only [length_move, length_eraseFeat])
  intro z
  apply Nat.eq_of_testBit_eq
  intro h
  rw [tile_eraseFeat g (move b x y), testBit_clr, testBit_move, testBit_move,
    tile_eraseFeat, tile_eraseFeat, tile_eraseFeat, testBit_clr, testBit_clr, testBit_clr]
  generalize decide (z = x ∨ z = y) = d
  generalize decide (h = g) = e
  cases (tile b z).testBit h <;> cases (tile b x).testBit h <;> cases (tile b y).testBit h <;>
    cases d <;> cases e <;> rfl

/-- Twins stay twins: a move deletes `f` from a tile exactly when it deletes `g`. -/
theorem Twins.move {b : Board} {f g : ℕ} (htw : Twins b f g) (x y : ℕ) :
    Twins (TilesProof.move b x y) f g := by
  intro t
  rw [testBit_move, testBit_move, htw t, htw x, htw y]

/-- A move deletes something in the original board iff it deletes something after `g` has
been removed. -/
theorem common_eraseFeat_ne_zero {b : Board} {f g : ℕ} (hfg : f ≠ g) (htw : Twins b f g)
    (x y : ℕ) : common (eraseFeat g b) x y ≠ 0 ↔ common b x y ≠ 0 := by
  rw [common_eraseFeat]
  constructor
  · intro h hc
    rw [hc, clr_zero] at h
    exact h rfl
  · intro h hc
    obtain ⟨i, hi⟩ := exists_testBit_of_ne_zero h
    have key : ∀ j, (common b x y).testBit j = true → j ≠ g → False := by
      intro j hj hjg
      have := congrArg (fun c => Nat.testBit c j) hc
      simp only [testBit_clr, Nat.zero_testBit] at this
      rw [hj] at this
      simp [hjg] at this
    by_cases hig : i = g
    · apply key f _ hfg
      simp only [common, Nat.testBit_land] at hi ⊢
      rw [htw x, htw y, ← hig]
      exact hi
    · exact key i hi hig

theorem cleared_eraseFeat {b : Board} {f g : ℕ} (hfg : f ≠ g) (htw : Twins b f g) :
    Cleared (eraseFeat g b) ↔ Cleared b := by
  constructor
  · intro h t
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases hjg : j = g
    · have hf := congrArg (fun c => Nat.testBit c f) (h t)
      simp only [tile_eraseFeat, testBit_clr, Nat.zero_testBit] at hf
      rw [hjg, ← htw t]
      simpa [hfg] using hf
    · have hj := congrArg (fun c => Nat.testBit c j) (h t)
      simp only [tile_eraseFeat, testBit_clr, Nat.zero_testBit] at hj
      simpa [hjg] using hj
  · intro h t
    rw [tile_eraseFeat, h t, clr_zero]

theorem all_eraseFeat {b : Board} {f g : ℕ} (hfg : f ≠ g) (htw : Twins b f g) :
    (eraseFeat g b).all (· == 0) = b.all (· == 0) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    exact all_of_cleared b ((cleared_eraseFeat hfg htw).mp (cleared_of_all _ h))
  · intro h
    exact all_of_cleared _ ((cleared_eraseFeat hfg htw).mpr (cleared_of_all _ h))

/-- The checker gives the same answer before and after removing `g`. -/
theorem checkPlay_eraseFeat {f g : ℕ} (hfg : f ≠ g) :
    ∀ (ys : List ℕ) (b : Board) (x : ℕ), Twins b f g →
      checkPlay (eraseFeat g b) x ys = checkPlay b x ys
  | [], b, _, htw => all_eraseFeat hfg htw
  | y :: ys, b, x, htw => by
    simp only [checkPlay]
    rw [move_eraseFeat, checkPlay_eraseFeat hfg ys (move b x y) y (htw.move x y)]
    have hiff := common_eraseFeat_ne_zero hfg htw x y
    by_cases hc : common b x y = 0
    · have hc' : common (eraseFeat g b) x y = 0 := by
        by_contra h'
        exact hiff.mp h' hc
      rw [hc, hc']
    · have e1 : (common (eraseFeat g b) x y != 0) = true := bne_iff_ne.mpr (hiff.mpr hc)
      have e2 : (common b x y != 0) = true := bne_iff_ne.mpr hc
      rw [e1, e2]

theorem solvable_iff_exists_checkPlay (b : Board) :
    Solvable b ↔ ∃ x ys, checkPlay b x ys = true := by
  constructor
  · rintro ⟨x, ys, b', hp, hc⟩
    exact ⟨x, ys, checkPlay_complete hp hc⟩
  · rintro ⟨x, ys, h⟩
    exact solvable_of_checkPlay h

/-- **Proposition 6 (twin features).** If two different features are on exactly the same
tiles, removing one of them from every tile does not change whether the board can be cleared
without teleports. -/
theorem solvable_eraseFeat_iff {b : Board} {f g : ℕ} (hfg : f ≠ g) (htw : Twins b f g) :
    Solvable (eraseFeat g b) ↔ Solvable b := by
  rw [solvable_iff_exists_checkPlay, solvable_iff_exists_checkPlay]
  constructor
  · rintro ⟨x, ys, h⟩
    exact ⟨x, ys, by rwa [checkPlay_eraseFeat hfg ys b x htw] at h⟩
  · rintro ⟨x, ys, h⟩
    exact ⟨x, ys, by rwa [checkPlay_eraseFeat hfg ys b x htw]⟩

end TilesProof
