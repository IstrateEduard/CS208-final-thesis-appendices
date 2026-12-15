import TilesProof.Share1
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tiles with teleports: Theorem 4 of Alberti et al.

In the real game a player may also move to a tile that shares no live feature with the current
one. Such a move deletes nothing; Alberti et al. call it a *teleport*. A teleport is *forced*
when the current tile is already empty. Their Theorem 4 (FUN 2026, Section 5) says that the
following are equivalent:

1. the board can be cleared (teleports allowed);
2. the board can be cleared in a single unbroken combo (standard moves and forced teleports);
3. every feature is on an even number of tiles.

This file proves that (`theorem4_teleports`), and more: if the board can be cleared at all,
then whatever moves have been made so far, the rest can still be cleared in a single combo
from wherever the player stands (`no_dead_end`). So playing arbitrary standard moves, and
teleporting only when forced, always clears the board.

`PlaysT` counts the teleports. A play with zero teleports is exactly a play of `Plays`
(`solvable_iff_zero_teleports`), which is how this file connects to the rest of the project.
-/

namespace TilesProof

/-! ## Plays with teleports -/

/-- `PlaysT b x k b'`: standing on tile `x` of board `b`, the player makes standard moves and
`k` teleports (moves to a different tile that shares no feature with the current one), and the
board becomes `b'`. -/
inductive PlaysT : Board → ℕ → ℕ → Board → Prop
  | nil (b : Board) (x : ℕ) : PlaysT b x 0 b
  | std {b : Board} {x y k : ℕ} {b' : Board} :
      Standard b x y → PlaysT (move b x y) y k b' → PlaysT b x k b'
  | tele {b : Board} {x y k : ℕ} {b' : Board} :
      x ≠ y → y < b.length → common b x y = 0 → PlaysT b y k b' → PlaysT b x (k + 1) b'

/-- `PlaysC b x b'`: a single unbroken combo. Every move is a standard move or a *forced*
teleport, one made from a tile whose features have all been deleted. -/
inductive PlaysC : Board → ℕ → Board → Prop
  | nil (b : Board) (x : ℕ) : PlaysC b x b
  | std {b : Board} {x y : ℕ} {b' : Board} :
      Standard b x y → PlaysC (move b x y) y b' → PlaysC b x b'
  | tele {b : Board} {x y : ℕ} {b' : Board} :
      tile b x = 0 → x ≠ y → y < b.length → PlaysC b y b' → PlaysC b x b'

/-- The board can be cleared, teleports allowed. -/
def SolvableT (b : Board) : Prop := ∃ x k b', PlaysT b x k b' ∧ Cleared b'

/-- The board can be cleared in a single unbroken combo. -/
def SolvableC (b : Board) : Prop := ∃ x b', PlaysC b x b' ∧ Cleared b'

/-- The board can be cleared with at most `k` teleports. -/
def SolvableWith (b : Board) (k : ℕ) : Prop := ∃ x j b', j ≤ k ∧ PlaysT b x j b' ∧ Cleared b'

theorem common_eq_zero_of_tile {b : Board} {x : ℕ} (h : tile b x = 0) (y : ℕ) :
    common b x y = 0 := by
  rw [common, h, Nat.zero_and]

/-- A single combo is a play whose teleports are all forced; count them. -/
theorem PlaysC.toT {b : Board} {x : ℕ} {b' : Board} (h : PlaysC b x b') :
    ∃ k, PlaysT b x k b' := by
  induction h with
  | nil b x => exact ⟨0, PlaysT.nil b x⟩
  | std hs _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, PlaysT.std hs hk⟩
  | tele h0 hxy hy _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, PlaysT.tele hxy hy (common_eq_zero_of_tile h0 _) hk⟩

theorem Plays.toT {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board} (h : Plays b x ys b') :
    PlaysT b x 0 b' := by
  induction h with
  | nil b x => exact PlaysT.nil b x
  | cons hs _ ih => exact PlaysT.std hs ih

theorem PlaysT.toPlays {b : Board} {x k : ℕ} {b' : Board} (h : PlaysT b x k b') :
    k = 0 → ∃ ys, Plays b x ys b' := by
  induction h with
  | nil b x => exact fun _ => ⟨[], Plays.nil b x⟩
  | @std b x y k b' hs _ ih =>
    intro hk
    obtain ⟨ys, hys⟩ := ih hk
    exact ⟨y :: ys, Plays.cons hs hys⟩
  | tele => exact fun hk => absurd hk (Nat.succ_ne_zero _)

/-- Zero teleports is the game without teleports. -/
theorem solvable_iff_zero_teleports (b : Board) : Solvable b ↔ SolvableWith b 0 := by
  constructor
  · rintro ⟨x, ys, b', hp, hc⟩
    exact ⟨x, 0, b', le_refl 0, hp.toT, hc⟩
  · rintro ⟨x, j, b', hj, hp, hc⟩
    obtain ⟨ys, hys⟩ := hp.toPlays (by omega)
    exact ⟨x, ys, b', hys, hc⟩

/-! ## The parity invariant -/

/-- Teleports change nothing on the board, so the parity argument still applies. -/
theorem PlaysT.holders_mod_two {b : Board} {x k : ℕ} {b' : Board} (h : PlaysT b x k b')
    (f : ℕ) : holders b f % 2 = holders b' f % 2 := by
  induction h with
  | nil => rfl
  | @std b x y k b' hs _ ih =>
    rw [holders_move hs.1 f]
    split_ifs <;> omega
  | tele _ _ _ _ ih => exact ih

theorem even_holders_of_solvableT {b : Board} (h : SolvableT b) (f : ℕ) :
    holders b f % 2 = 0 := by
  obtain ⟨x, k, b', hp, hc⟩ := h
  rw [hp.holders_mod_two f, holders_of_cleared hc f]

theorem even_holders_move {b : Board} {x y : ℕ} (hs : Standard b x y)
    (heven : ∀ f, holders b f % 2 = 0) (f : ℕ) : holders (move b x y) f % 2 = 0 := by
  have h := heven f
  rw [holders_move hs.1 f] at h
  split_ifs at h <;> omega

/-! ## A standard move lowers the weight of the board -/

/-- The weight of a board: the sum of its tiles, read as numbers. -/
def weight (b : Board) : ℕ := ∑ t ∈ Finset.range b.length, tile b t

theorem tile_move_le (b : Board) (x y t : ℕ) : tile (move b x y) t ≤ tile b t :=
  Nat.le_of_testBit (fun _ h => testBit_of_testBit_move h)

theorem lt_length_of_ne_zero' {b : Board} {x : ℕ} (h : tile b x ≠ 0) : x < b.length := by
  by_contra hc
  exact h (tile_of_le b x (by omega))

theorem weight_move_lt {b : Board} {x y : ℕ} (hs : Standard b x y) :
    weight (move b x y) < weight b := by
  have hx0 : tile b x ≠ 0 := fun h0 => hs.2 (common_eq_zero_of_tile h0 y)
  unfold weight
  rw [length_move]
  apply Finset.sum_lt_sum
  · intro t _
    exact tile_move_le b x y t
  · refine ⟨x, Finset.mem_range.mpr (lt_length_of_ne_zero' hx0), ?_⟩
    apply lt_of_le_of_ne (tile_move_le b x y x)
    intro heq
    rw [tile_move, if_pos (Or.inl rfl)] at heq
    apply hs.2
    apply Nat.eq_of_testBit_eq
    intro f
    have hf := congrArg (fun n => Nat.testBit n f) heq
    simp only [Nat.testBit_xor] at hf
    rw [Nat.zero_testBit]
    revert hf
    cases (tile b x).testBit f <;> cases (common b x y).testBit f <;> simp

/-! ## Clearing the board in a single combo -/

/-- On a board where every feature is on an even number of tiles, a tile that still has a
feature shares it with some other tile: a standard move is available. -/
theorem exists_standard {b : Board} (heven : ∀ f, holders b f % 2 = 0) {x : ℕ}
    (hx : tile b x ≠ 0) : ∃ y, Standard b x y := by
  obtain ⟨f, hf⟩ := Nat.exists_testBit_of_ne_zero hx
  by_contra hno
  push Not at hno
  have hset : (Finset.range b.length).filter (fun z => (tile b z).testBit f = true) = {x} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hz⟩
      by_contra hzx
      apply hno z ⟨fun e => hzx e.symm, ?_⟩
      intro h0
      have hc : (common b x z).testBit f = true := by
        rw [common, Nat.testBit_land, hf, hz]
        rfl
      rw [h0, Nat.zero_testBit] at hc
      exact Bool.false_ne_true hc
    · rintro rfl
      exact ⟨lt_length_of_testBit hf, hf⟩
  have h := heven f
  unfold holders at h
  rw [hset, Finset.card_singleton] at h
  omega

theorem playsC_of_even_aux (n : ℕ) : ∀ (b : Board), weight b < n →
    (∀ f, holders b f % 2 = 0) → ∀ x, ∃ b', PlaysC b x b' ∧ Cleared b' := by
  induction n with
  | zero => intro b hw; omega
  | succ n ih =>
    intro b hw heven
    have step : ∀ x, tile b x ≠ 0 → ∃ b', PlaysC b x b' ∧ Cleared b' := by
      intro x hx
      obtain ⟨y, hs⟩ := exists_standard heven hx
      have hw' : weight (move b x y) < n := by
        have := weight_move_lt hs
        omega
      obtain ⟨b', hp, hc⟩ := ih (move b x y) hw' (even_holders_move hs heven) y
      exact ⟨b', PlaysC.std hs hp, hc⟩
    intro x
    by_cases hx : tile b x = 0
    · by_cases hcl : Cleared b
      · exact ⟨b, PlaysC.nil b x, hcl⟩
      · unfold Cleared at hcl
        push Not at hcl
        obtain ⟨y, hy⟩ := hcl
        have hxy : x ≠ y := fun e => hy (e ▸ hx)
        obtain ⟨b', hp, hc⟩ := step y hy
        exact ⟨b', PlaysC.tele hx hxy (lt_length_of_ne_zero' hy) hp, hc⟩
    · exact step x hx

/-- **A single combo from any tile.** If every feature is on an even number of tiles, the
board can be cleared in a single unbroken combo starting from any tile at all. -/
theorem playsC_of_even {b : Board} (heven : ∀ f, holders b f % 2 = 0) (x : ℕ) :
    ∃ b', PlaysC b x b' ∧ Cleared b' :=
  playsC_of_even_aux (weight b + 1) b (Nat.lt_succ_self _) heven x

/-- **Theorem 4 of Alberti et al.** A board can be cleared (teleports allowed) if and only if
it can be cleared in a single unbroken combo, if and only if every feature is on an even number
of tiles. -/
theorem theorem4_teleports (b : Board) :
    (SolvableT b ↔ ∀ f, holders b f % 2 = 0) ∧ (SolvableC b ↔ ∀ f, holders b f % 2 = 0) := by
  have hCT : SolvableC b → SolvableT b := fun ⟨x, b', hp, hc⟩ => by
    obtain ⟨k, hk⟩ := hp.toT
    exact ⟨x, k, b', hk, hc⟩
  have hEC : (∀ f, holders b f % 2 = 0) → SolvableC b := fun h => by
    obtain ⟨b', hp, hc⟩ := playsC_of_even h 0
    exact ⟨0, b', hp, hc⟩
  exact ⟨⟨even_holders_of_solvableT, fun h => hCT (hEC h)⟩,
    ⟨fun h => even_holders_of_solvableT (hCT h), hEC⟩⟩

/-- **No dead ends.** If the board can be cleared at all, then after any moves whatsoever
(teleports included), standing on any tile, the player can still clear what is left in a
single unbroken combo. -/
theorem no_dead_end {b : Board} (h : SolvableT b) {x k : ℕ} {b' : Board}
    (hp : PlaysT b x k b') (z : ℕ) : ∃ b'', PlaysC b' z b'' ∧ Cleared b'' := by
  apply playsC_of_even
  intro f
  rw [← hp.holders_mod_two f]
  exact even_holders_of_solvableT h f

end TilesProof
