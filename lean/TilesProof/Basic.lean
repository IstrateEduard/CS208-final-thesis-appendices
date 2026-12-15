import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Bitwise

/-!
# NYT Tiles without teleports: the rules

This file states the rules of the game as Alberti, Chierichetti, Giacchini, Muscillo,
Panconesi and Tani formalise them ("Man, These New York Times Games Are Hard!", FUN 2026,
arXiv:2509.10846, Definition 21 and the proof of their sharing-number-1 theorem), in the form
used by `research/tiles/tiles_np_complete.md`, Section 1.

* A *board* is a list of tiles. A tile is a natural number read in binary: feature `f` is on
  tile `t` exactly when bit `f` of `t` is 1 (`t.testBit f`). Every finite set of features
  `{0, 1, 2, …}` is a tile, so nothing is lost by this encoding.
* A *standard move* goes from the current tile `x` to a different tile `y` that shares at
  least one feature with `x`, and deletes from both tiles every feature they share.
  A move to a tile that shares nothing would be a teleport; it is not allowed here.
* The board is *solvable without teleports* if, starting on some tile, a sequence of
  standard moves deletes every feature.
-/

namespace TilesProof

/-- A board: tile number `i` is the `i`-th entry of the list; tiles past the end are empty. -/
abbrev Board := List ℕ

/-- Tile `i` of a board. -/
def tile (b : Board) (i : ℕ) : ℕ := b.getD i 0

/-- The features shared by tiles `x` and `y`. -/
def common (b : Board) (x y : ℕ) : ℕ := tile b x &&& tile b y

/-- Replace each tile `t` at position `x` or `y` by `t xor c`; positions are counted from `i`. -/
def xorAt (c x y : ℕ) : ℕ → Board → Board
  | _, [] => []
  | i, t :: ts => (if i = x ∨ i = y then t ^^^ c else t) :: xorAt c x y (i + 1) ts

/-- A move between tiles `x` and `y`: every feature that is on both is deleted from both. -/
def move (b : Board) (x y : ℕ) : Board := xorAt (common b x y) x y 0 b

/-- A standard move: two different tiles that share at least one feature. -/
def Standard (b : Board) (x y : ℕ) : Prop := x ≠ y ∧ common b x y ≠ 0

/-- `Plays b x ys b'`: standing on tile `x` of board `b`, the player moves to the tiles of
`ys` in turn, every move standard, and the board becomes `b'`. -/
inductive Plays : Board → ℕ → List ℕ → Board → Prop
  | nil (b : Board) (x : ℕ) : Plays b x [] b
  | cons {b : Board} {x y : ℕ} {ys : List ℕ} {b' : Board} :
      Standard b x y → Plays (move b x y) y ys b' → Plays b x (y :: ys) b'

/-- Every tile is empty. -/
def Cleared (b : Board) : Prop := ∀ i, tile b i = 0

/-- The board can be cleared without teleports. -/
def Solvable (b : Board) : Prop := ∃ x ys b', Plays b x ys b' ∧ Cleared b'

/-- The pairs of tiles used by the moves, in order. -/
def edges : ℕ → List ℕ → List (Sym2 ℕ)
  | _, [] => []
  | x, y :: ys => s(x, y) :: edges y ys

/-- The tile on which the play ends. -/
def lastTile : ℕ → List ℕ → ℕ
  | x, [] => x
  | _, y :: ys => lastTile y ys

/-! ## Basic lemmas about tiles and moves -/

@[simp] theorem tile_nil (i : ℕ) : tile [] i = 0 := by simp [tile]

@[simp] theorem tile_cons_zero (t : ℕ) (ts : Board) : tile (t :: ts) 0 = t := by simp [tile]

@[simp] theorem tile_cons_succ (t : ℕ) (ts : Board) (i : ℕ) :
    tile (t :: ts) (i + 1) = tile ts i := by simp [tile]

theorem tile_of_le : ∀ (b : Board) (i : ℕ), b.length ≤ i → tile b i = 0
  | [], i, _ => by simp
  | t :: ts, 0, h => by simp at h
  | t :: ts, i + 1, h => by
      rw [tile_cons_succ]
      exact tile_of_le ts i (by simp at h; omega)

@[simp] theorem length_xorAt (c x y : ℕ) :
    ∀ (i : ℕ) (b : Board), (xorAt c x y i b).length = b.length
  | _, [] => rfl
  | i, t :: ts => by simp [xorAt, length_xorAt c x y (i + 1) ts]

@[simp] theorem length_move (b : Board) (x y : ℕ) : (move b x y).length = b.length := by
  simp [move]

theorem tile_xorAt (c x y : ℕ) : ∀ (i : ℕ) (b : Board) (j : ℕ), j < b.length →
    tile (xorAt c x y i b) j = if i + j = x ∨ i + j = y then tile b j ^^^ c else tile b j
  | _, [], j, h => by simp at h
  | i, t :: ts, 0, _ => by simp [xorAt]
  | i, t :: ts, j + 1, h => by
      simp only [xorAt, tile_cons_succ]
      rw [tile_xorAt c x y (i + 1) ts j (by simp at h; omega)]
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e]

/-- The effect of a move on one tile. -/
theorem tile_move (b : Board) (x y z : ℕ) :
    tile (move b x y) z = if z = x ∨ z = y then tile b z ^^^ common b x y else tile b z := by
  unfold move
  by_cases hz : z < b.length
  · rw [tile_xorAt _ _ _ 0 b z hz, Nat.zero_add]
  · have h0 : tile b z = 0 := tile_of_le b z (by omega)
    have h1 : tile (xorAt (common b x y) x y 0 b) z = 0 :=
      tile_of_le _ z (by rw [length_xorAt]; omega)
    rw [h1, h0]
    split_ifs with h
    · rcases h with rfl | rfl
      · simp [common, h0]
      · simp [common, h0]
    · rfl

/-- The effect of a move on one feature of one tile: it disappears exactly when the tile is
one of the two tiles of the move and the feature is on both of them. -/
theorem testBit_move (b : Board) (x y z f : ℕ) :
    (tile (move b x y) z).testBit f =
      ((tile b z).testBit f &&
        !(decide (z = x ∨ z = y) && ((tile b x).testBit f && (tile b y).testBit f))) := by
  rw [tile_move]
  split_ifs with h
  · rcases h with rfl | rfl
    · simp only [common, Nat.testBit_xor, Nat.testBit_land, true_or, decide_true,
        Bool.true_and]
      cases (tile b z).testBit f <;> cases (tile b y).testBit f <;> rfl
    · simp only [common, Nat.testBit_xor, Nat.testBit_land, or_true, decide_true,
        Bool.true_and]
      cases (tile b x).testBit f <;> cases (tile b z).testBit f <;> rfl
  · simp [h]

/-- Moves only delete features. -/
theorem testBit_of_testBit_move {b : Board} {x y z f : ℕ}
    (h : (tile (move b x y) z).testBit f = true) : (tile b z).testBit f = true := by
  rw [testBit_move, Bool.and_eq_true] at h
  exact h.1

/-- A tile that is not one of the two tiles of a move does not change. -/
theorem tile_move_of_ne {b : Board} {x y z : ℕ} (hx : z ≠ x) (hy : z ≠ y) :
    tile (move b x y) z = tile b z := by
  rw [tile_move, if_neg (by tauto)]

theorem common_comm (b : Board) (x y : ℕ) : common b x y = common b y x := by
  unfold common; exact Nat.land_comm _ _

/-- After a move between `x` and `y`, the two tiles share nothing. -/
theorem common_move_self (b : Board) (x y : ℕ) : common (move b x y) x y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro f
  simp only [common, Nat.testBit_land, testBit_move, Nat.zero_testBit, true_or, or_true,
    decide_true, Bool.true_and]
  cases (tile b x).testBit f <;> cases (tile b y).testBit f <;> rfl

/-- Along a play, features are only ever deleted. -/
theorem Plays.testBit_le {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {z f : ℕ} :
    (tile b' z).testBit f = true → (tile b z).testBit f = true := by
  induction h with
  | nil => exact id
  | cons _ _ ih => exact fun h' => testBit_of_testBit_move (ih h')

/-- If two tiles share nothing, they still share nothing after features are deleted. -/
theorem common_eq_zero_of_le {b b' : Board}
    (hle : ∀ z f, (tile b' z).testBit f = true → (tile b z).testBit f = true)
    {u v : ℕ} (h : common b u v = 0) : common b' u v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro f
  have hf : (common b u v).testBit f = false := by rw [h, Nat.zero_testBit]
  simp only [common, Nat.testBit_land, Nat.zero_testBit] at hf ⊢
  cases hu : (tile b' u).testBit f
  · rfl
  · cases hv : (tile b' v).testBit f
    · rfl
    · rw [hle u f hu, hle v f hv] at hf
      exact absurd hf (by decide)

end TilesProof
