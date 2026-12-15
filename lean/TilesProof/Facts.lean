import TilesProof.Basic

/-!
# Basic facts about every teleport-free play

These are the facts of Section 3 of `research/tiles/tiles_np_complete.md`, proved here for
every board, not only for the boards of the construction.

* `Plays.edges_nodup` (**Fact 1**): no pair of tiles is used twice.
* `Plays.degree_mod_two`: in the graph of used pairs, every tile has even degree except
  possibly the first and the last tile of the play.
* `Plays.visits`: a play that clears the board visits every tile that had a feature.
* `even_holders_of_solvable` (the parity argument of Alberti et al.): in a board that can be
  cleared without teleports, every feature is on an even number of tiles.
-/

namespace TilesProof

/-! ## Fact 1: each pair of tiles is used at most once -/

/-- If two tiles share nothing, no later move goes between them. -/
theorem Plays.not_mem_edges {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {u v : ℕ} (huv : common b u v = 0) : s(u, v) ∉ edges x ys := by
  induction h with
  | nil => simp [edges]
  | @cons b x y ys b' hs hp ih =>
    rw [edges, List.mem_cons, not_or]
    constructor
    · intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs.2 huv
      · exact hs.2 (by rw [common_comm]; exact huv)
    · exact ih (common_eq_zero_of_le (fun _ _ => testBit_of_testBit_move) huv)

/-- **Fact 1.** A teleport-free play never uses the same pair of tiles twice. -/
theorem Plays.edges_nodup {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') : (edges x ys).Nodup := by
  induction h with
  | nil => simp [edges]
  | @cons b x y ys b' hs hp ih =>
    rw [edges, List.nodup_cons]
    exact ⟨hp.not_mem_edges (common_move_self b x y), ih⟩

/-! ## Degrees in the graph of used pairs -/

/-- The number of used pairs that contain tile `v`. By Fact 1 this is the degree of `v` in the
graph whose edges are the pairs used by the play. -/
def degree (x : ℕ) (ys : List ℕ) (v : ℕ) : ℕ := (edges x ys).countP (fun e => decide (v ∈ e))

theorem lastTile_cons (x y : ℕ) (ys : List ℕ) : lastTile x (y :: ys) = lastTile y ys := rfl

/-- Every tile has even degree, except the first and the last tile of the play (which both
have odd degree when they are different). -/
theorem Plays.degree_mod_two {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (v : ℕ) :
    degree x ys v % 2 =
      ((if v = x then 1 else 0) + (if v = lastTile x ys then 1 else 0)) % 2 := by
  induction h with
  | nil b x =>
    simp only [degree, edges, List.countP_nil, lastTile]
    by_cases h : v = x <;> simp [h]
  | @cons b x y ys b' hs hp ih =>
    have hxy : x ≠ y := hs.1
    unfold degree at ih ⊢
    rw [edges, List.countP_cons, lastTile_cons]
    generalize (edges y ys).countP (fun e => decide (v ∈ e)) = D at ih ⊢
    generalize lastTile y ys = L at ih ⊢
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    split_ifs at ih ⊢ <;> omega

/-- At most two tiles have odd degree: the first and the last tile of the play. -/
theorem Plays.eq_of_odd_degree {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {v : ℕ} (hv : degree x ys v % 2 = 1) :
    v = x ∨ v = lastTile x ys := by
  have hd := h.degree_mod_two v
  by_contra hc
  rw [not_or] at hc
  rw [if_neg hc.1, if_neg hc.2] at hd
  omega

/-! ## A play that clears the board visits every tile that had a feature -/

theorem Plays.mem_of_ne {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {z : ℕ} (hz : tile b' z ≠ tile b z) : z = x ∨ z ∈ ys := by
  induction h with
  | nil => exact absurd rfl hz
  | @cons b x y ys b' hs hp ih =>
    by_cases hzx : z = x
    · exact Or.inl hzx
    · by_cases hzy : z = y
      · exact Or.inr (by simp [hzy])
      · right
        have hsame : tile (move b x y) z = tile b z := tile_move_of_ne hzx hzy
        rcases ih (by rw [hsame]; exact hz) with h' | h'
        · exact absurd h' hzy
        · exact List.mem_cons_of_mem _ h'

theorem Plays.visits {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (hc : Cleared b') {z : ℕ} (hz : tile b z ≠ 0) : z = x ∨ z ∈ ys :=
  h.mem_of_ne (by rw [hc z]; exact fun e => hz e.symm)

/-! ## The parity argument: every feature is on an even number of tiles -/

/-- The number of tiles that carry feature `f`. -/
def holders (b : Board) (f : ℕ) : ℕ :=
  ((Finset.range b.length).filter (fun z => (tile b z).testBit f = true)).card

theorem lt_length_of_testBit {b : Board} {z f : ℕ} (h : (tile b z).testBit f = true) :
    z < b.length := by
  by_contra hc
  rw [tile_of_le b z (by omega), Nat.zero_testBit] at h
  exact Bool.false_ne_true h

theorem holders_move {b : Board} {x y : ℕ} (hxy : x ≠ y) (f : ℕ) :
    holders b f = holders (move b x y) f + (if (common b x y).testBit f then 2 else 0) := by
  unfold holders
  rw [length_move]
  by_cases hc : (common b x y).testBit f = true
  · have hxyf : (tile b x).testBit f = true ∧ (tile b y).testBit f = true := by
      simpa [common, Nat.testBit_land] using hc
    rw [if_pos hc]
    have hset : (Finset.range b.length).filter (fun z => (tile (move b x y) z).testBit f = true)
        = ((Finset.range b.length).filter (fun z => (tile b z).testBit f = true)) \ {x, y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, testBit_move, hxyf.1, hxyf.2, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      tauto
    have hsub : ({x, y} : Finset ℕ) ⊆
        (Finset.range b.length).filter (fun z => (tile b z).testBit f = true) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp [Finset.mem_filter, lt_length_of_testBit hxyf.1, hxyf.1]
      · simp [Finset.mem_filter, lt_length_of_testBit hxyf.2, hxyf.2]
    rw [hset, ← Finset.card_sdiff_add_card_eq_card hsub, Finset.card_pair hxy]
  · rw [if_neg hc, Nat.add_zero]
    congr 1
    apply Finset.filter_congr
    intro z _
    have hxy' : ((tile b x).testBit f && (tile b y).testBit f) = false := by
      simpa [common, Nat.testBit_land] using hc
    rw [testBit_move, hxy']
    simp

theorem Plays.holders_mod_two {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (f : ℕ) : holders b f % 2 = holders b' f % 2 := by
  induction h with
  | nil => rfl
  | @cons b x y ys b' hs hp ih =>
    rw [holders_move hs.1 f]
    split_ifs <;> omega

theorem holders_of_cleared {b : Board} (h : Cleared b) (f : ℕ) : holders b f = 0 := by
  unfold holders
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _
  rw [h z, Nat.zero_testBit]
  exact Bool.false_ne_true

/-- **The parity obstruction** (Alberti et al.; a consequence of Fact 2 of the note): if a board
can be cleared without teleports, every feature is on an even number of tiles. -/
theorem even_holders_of_solvable {b : Board} (h : Solvable b) (f : ℕ) : holders b f % 2 = 0 := by
  obtain ⟨x, ys, b', hp, hc⟩ := h
  rw [hp.holders_mod_two f, holders_of_cleared hc f]

end TilesProof
