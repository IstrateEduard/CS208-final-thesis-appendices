import TilesProof.Theorem3
import Mathlib.Data.Sym.Card

/-!
# Membership in NP, and the size of `I(G)`

`research/tiles/tiles_np_complete.md`, Section 3 ("Membership in NP") and Section 5.

* `Plays.length_le`: by Fact 1, a play on a board of `n` tiles has at most `n(n-1)/2` moves.
* `checkPlay_iff`: the checker `checkPlay` of `Construction.lean` accepts a start tile and a
  list of tiles exactly when they form a teleport-free play that clears the board.
* `solvable_iff_certificate`: a board of `n` tiles is solvable without teleports if and only
  if the checker accepts a start tile `x ≤ n` and a list of at most `n(n-1)/2` tiles, each
  below `n`. This is the certificate of membership in NP.
* `boardI_size`: `I(G)` has `3n` tiles and uses only the features `0, …, 3n + n² - 1`, so its
  size is polynomial in `n`.

Lean has no cost model, so running times are not part of the statements: `checkPlay` does one
bitwise `and` and one `xor` per move, and `boardI` is written out directly.
-/

namespace TilesProof

/-- A list of distinct pairs of distinct numbers below `n` has at most `n(n-1)/2` entries. -/
theorem length_le_choose {n : ℕ} {L : List (Sym2 ℕ)} (hnd : L.Nodup)
    (h : ∀ e ∈ L, ∃ u v, e = s(u, v) ∧ u ≠ v ∧ u < n ∧ v < n) : L.length ≤ n.choose 2 := by
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_range n, ← Sym2.card_image_offDiag]
  apply Finset.card_le_card
  intro e he
  rw [List.mem_toFinset] at he
  obtain ⟨u, v, rfl, huv, hu, hv⟩ := h e he
  rw [Finset.mem_image]
  exact ⟨(u, v), Finset.mem_offDiag.mpr
    ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv, huv⟩, rfl⟩

theorem length_edges : ∀ (x : ℕ) (ys : List ℕ), (edges x ys).length = ys.length
  | _, [] => rfl
  | _, _ :: ys => by rw [edges, List.length_cons, List.length_cons, length_edges _ ys]

/-- A standard move is between two tiles of the board. -/
theorem Standard.lt {b : Board} {x y : ℕ} (h : Standard b x y) :
    x < b.length ∧ y < b.length := by
  obtain ⟨_, hc⟩ := h
  constructor
  · by_contra h'
    exact hc (by rw [common, tile_of_le b x (by omega), Nat.zero_and])
  · by_contra h'
    exact hc (by rw [common, tile_of_le b y (by omega), Nat.and_zero])

/-- Every tile named by a play is a tile of the board. -/
theorem Plays.mem_lt {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board} (h : Plays b x ys b') :
    ∀ y ∈ ys, y < b.length := by
  induction h with
  | nil => intro y hy; simp at hy
  | @cons b x y ys b' hs hp ih =>
    intro z hz
    rw [List.mem_cons] at hz
    rcases hz with hz | hz
    · rw [hz]; exact hs.lt.2
    · have := ih z hz; rwa [length_move] at this

theorem Plays.edge_lt {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board} (h : Plays b x ys b') :
    ∀ e ∈ edges x ys, ∃ u v, e = s(u, v) ∧ u ≠ v ∧ u < b.length ∧ v < b.length := by
  induction h with
  | nil => intro e he; simp [edges] at he
  | @cons b x y ys b' hs hp ih =>
    intro e he
    rw [edges, List.mem_cons] at he
    rcases he with he | he
    · exact ⟨x, y, he, hs.1, hs.lt.1, hs.lt.2⟩
    · obtain ⟨u, v, h1, h2, h3, h4⟩ := ih e he
      rw [length_move] at h3 h4
      exact ⟨u, v, h1, h2, h3, h4⟩

/-- **A solution is short.** A teleport-free play on a board of `n` tiles has at most
`n(n-1)/2` moves, because no pair of tiles is used twice (Fact 1). -/
theorem Plays.length_le {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board} (h : Plays b x ys b') :
    ys.length ≤ b.length.choose 2 := by
  rw [← length_edges x ys]
  exact length_le_choose h.edges_nodup h.edge_lt

theorem all_of_cleared : ∀ (b : Board), Cleared b → b.all (· == 0) = true
  | [], _ => rfl
  | t :: ts, h => by
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, all_of_cleared ts (fun i => by rw [← tile_cons_succ t ts i]; exact h (i + 1))⟩
    have h0 := h 0
    rw [tile_cons_zero] at h0
    rw [h0]; rfl

/-- The checker accepts every teleport-free play that clears the board. -/
theorem checkPlay_complete {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (hc : Cleared b') : checkPlay b x ys = true := by
  induction h with
  | nil b x => exact all_of_cleared b hc
  | @cons b x y ys b' hs hp ih =>
    simp only [checkPlay, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hs.1, hs.2⟩, ih hc⟩

/-- **The checker is exact**: it accepts precisely the teleport-free plays that clear the
board. -/
theorem checkPlay_iff (b : Board) (x : ℕ) (ys : List ℕ) :
    checkPlay b x ys = true ↔ ∃ b', Plays b x ys b' ∧ Cleared b' :=
  ⟨checkPlay_sound b x ys, fun ⟨_, hp, hc⟩ => checkPlay_complete hp hc⟩

/-- **Membership in NP.** A board of `n` tiles is solvable without teleports if and only if
the checker accepts a certificate of polynomial size: a start tile `x ≤ n` and at most
`n(n-1)/2` further tiles, each below `n`. -/
theorem solvable_iff_certificate (b : Board) :
    Solvable b ↔ ∃ x ys, x ≤ b.length ∧ (∀ y ∈ ys, y < b.length) ∧
      ys.length ≤ b.length.choose 2 ∧ checkPlay b x ys = true := by
  constructor
  · rintro ⟨x, ys, b', hp, hc⟩
    cases ys with
    | nil =>
      cases hp
      exact ⟨0, [], Nat.zero_le _, by simp, by simp, checkPlay_complete (Plays.nil b 0) hc⟩
    | cons y ys' =>
      have hx : x < b.length := by
        cases hp with
        | cons hs _ => exact hs.lt.1
      exact ⟨x, y :: ys', hx.le, hp.mem_lt, hp.length_le, checkPlay_complete hp hc⟩
  · rintro ⟨x, ys, -, -, -, h⟩
    exact solvable_of_checkPlay h

/-- **`I(G)` has polynomial size**: `3n` tiles, each a set of features below `3n + n²`. -/
theorem boardI_size (G : Graph) :
    (boardI G).length = 3 * G.n ∧ ∀ t, tile (boardI G) t < 2 ^ (3 * G.n + G.n * G.n) := by
  refine ⟨length_boardI G, fun t => Nat.lt_pow_two_of_testBit _ (fun f hf => ?_)⟩
  by_contra hb
  rw [Bool.not_eq_false, testBit_boardI] at hb
  obtain ⟨ht, hb⟩ := hb
  have hv : t / 3 < G.n := by omega
  have hE : ∀ w, w < G.n → featE G (t / 3) w < 3 * G.n + G.n * G.n := by
    intro w hw
    unfold featE
    have h1 : min (t / 3) w ≤ G.n - 1 := by omega
    have h2 : max (t / 3) w ≤ G.n - 1 := by omega
    have h3 : G.n * min (t / 3) w ≤ G.n * (G.n - 1) := Nat.mul_le_mul_left _ h1
    have h4 : G.n * (G.n - 1) + G.n = G.n * G.n := by
      cases h : G.n with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  rcases hb with ⟨_, h | h | ⟨w, hw, -, h⟩⟩ | ⟨_, h | h | ⟨w, hw, -, h⟩⟩ | ⟨_, h | h⟩
  all_goals first
    | (have := hE w hw; omega)
    | (simp only [featA, featC, featD] at h; omega)

end TilesProof
