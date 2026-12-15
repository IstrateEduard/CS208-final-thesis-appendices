import TilesProof.TwoFeatures

/-!
# Sharing number at most 1: the theorem of Alberti et al.

Alberti, Chierichetti, Giacchini, Muscillo, Panconesi and Tani, "Man, These New York Times Games
Are Hard!" (FUN 2026), Theorem 24: an instance in which any two tiles share at most one feature
is solvable without teleports if and only if its *structure graph* (features on one side, tiles
on the other, each tile joined to its features, their Definition 22) has an Eulerian trail that
starts and ends at tile vertices. In Lean the structure graph is `TF b` of `TwoFeatures.lean`,
and the statement is `theorem24`.

`share1_iff` is the same result as a test: every feature is on an even number of tiles, the
non-empty tiles are connected, and at most two tiles have an odd number of features (the form
used in `research/tiles/tiles_easy_cases.md`, Theorem 8). Lean proves the characterization, not
the linear running time. `share0_iff`: with sharing number 0 no move is possible, so a board is
solvable iff it is already empty (the case s = 0 of the dichotomy in `tiles_sharing2.md`).
-/

namespace TilesProof

/-- Any two different tiles share at most one feature: sharing number at most 1. -/
def Share1 (b : Board) : Prop := ∀ X Y, X ≠ Y → (featSet b X ∩ featSet b Y).card ≤ 1

/-- The number of tiles with an odd number of features. -/
def oddTiles (b : Board) : ℕ :=
  ((Finset.range b.length).filter (fun t => (featSet b t).card % 2 = 1)).card

/-- An Eulerian trail of the structure graph `TF b` that starts and ends at tile vertices: a
walk along edges of `TF b` that uses no edge twice and uses every edge (a tile and one of its
features). -/
def EulerTF (b : Board) : Prop :=
  ∃ x ys, x < b.length ∧ lastTile x ys < b.length ∧ (∀ e ∈ pairs x ys, TF b e.1 e.2) ∧
    (edges x ys).Nodup ∧ ∀ t f, (tile b t).testBit f = true → s(t, b.length + f) ∈ edges x ys

theorem Share1.move {b : Board} (h : Share1 b) (x y : ℕ) : Share1 (move b x y) := fun X Y hXY =>
  le_trans (Finset.card_le_card (Finset.inter_subset_inter (featSet_move_sub b x y X)
    (featSet_move_sub b x y Y))) (h X Y hXY)

theorem Share1.card_inter {b : Board} (h : Share1 b) {x y : ℕ} (hs : Standard b x y) :
    (featSet b x ∩ featSet b y).card = 1 := by
  have := card_inter_pos hs
  have := h x y hs.1
  omega

/-- At sharing number at most 1 every move deletes exactly one feature, so each tile loses one
feature per move it takes part in. -/
theorem Plays.card_featSet1 {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (hp : Plays b x ys b') : Share1 b →
      ∀ v, (featSet b v).card = (featSet b' v).card + degree x ys v := by
  induction hp with
  | nil b x => intro _ v; simp [degree, edges]
  | @cons b x y ys b' hs hp ih =>
    intro hsh v
    rw [card_featSet_step (hsh.card_inter hs) v, ih (hsh.move x y) v, degree_cons]
    omega

/-- **Sharing number at most 1, "only if".** A solvable board has every feature on an even
number of tiles, its non-empty tiles connected, and at most two tiles with an odd number of
features (the first and the last tile of the solution). -/
theorem share1_only_if {b : Board} (hsh : Share1 b) (hsol : Solvable b) :
    (∀ f, holders b f % 2 = 0) ∧
    (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
    oddTiles b ≤ 2 := by
  have heven := even_holders_of_solvable hsol
  obtain ⟨x, ys, b', hp, hc⟩ := hsol
  refine ⟨heven, fun X Y hX hY => ?_, ?_⟩
  · have hreach := reach_walk x ys hp.pairs_standard
    have hXr := hreach X (List.mem_cons.mpr (hp.visits hc hX))
    have hYr := hreach Y (List.mem_cons.mpr (hp.visits hc hY))
    exact (rtg_symm (fun a c h => h.symm') hXr).trans hYr
  · have hcard : ∀ v, (featSet b v).card = degree x ys v := by
      intro v
      rw [hp.card_featSet1 hsh v, featSet_cleared hc v, Finset.card_empty, Nat.zero_add]
    calc oddTiles b ≤ ({x, lastTile x ys} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter, hcard v] at hv
          rcases hp.eq_of_odd_degree hv.2 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two

section Structure

open Classical

variable (b : Board)

/-- The vertices of odd degree in the structure graph are the tiles with an odd number of
features, when every feature is on an even number of tiles. -/
theorem TF_odd1 (heven : ∀ f, holders b f % 2 = 0) {v : ℕ} (hv : v < b.length + b.sum)
    (hodd : ((Finset.range (b.length + b.sum)).filter (TF b v)).card % 2 = 1) :
    v < b.length ∧ (featSet b v).card % 2 = 1 := by
  by_cases hvN : v < b.length
  · rw [TF_deg_tile b hvN] at hodd
    exact ⟨hvN, hodd⟩
  · exfalso
    obtain ⟨f, rfl⟩ : ∃ f, v = b.length + f := ⟨v - b.length, by omega⟩
    rw [TF_deg_feat b f] at hodd
    have := heven f
    omega

theorem TF_odd_card1 (heven : ∀ f, holders b f % 2 = 0) (hodd : oddTiles b ≤ 2) :
    ((Finset.range (b.length + b.sum)).filter
      (fun X => ((Finset.range (b.length + b.sum)).filter (TF b X)).card % 2 = 1)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) hodd
  intro v hv
  rw [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨hvN, h1⟩ := TF_odd1 b heven hv.1 hv.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvN, h1⟩

/-- With every feature on an even number of tiles, the non-empty tiles connected and at most two
tiles with an odd number of features, the structure graph has an Eulerian trail from a tile to
a tile (Hierholzer). -/
theorem eulerTF_of (hb : b ≠ []) (heven : ∀ f, holders b f % 2 = 0)
    (hconn : ∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y)
    (hodd : oddTiles b ≤ 2) : EulerTF b := by
  have hlen : 0 < b.length := by
    cases b with
    | nil => exact absurd rfl hb
    | cons _ _ => simp
  by_cases hall : ∀ t, tile b t = 0
  · refine ⟨0, [], hlen, hlen, by simp [pairs], by simp [edges], fun t f hf => ?_⟩
    rw [hall t, Nat.zero_testBit] at hf
    exact absurd hf (by decide)
  push_neg at hall
  obtain ⟨x₀, hx₀⟩ := hall
  obtain ⟨x, ys, hadj, hnd, hends, hsat⟩ := exists_euler_trail (TF_symm b) (TF_irr b) (TF_lt b)
    x₀ (TF_odd_card1 b heven hodd)
  obtain ⟨hxN, hx0, hlN⟩ : x < b.length ∧ tile b x ≠ 0 ∧ lastTile x ys < b.length := by
    rcases hends with ⟨rfl, hl⟩ | ⟨hxn, hxo, hln, hlo⟩
    · exact ⟨lt_length_of_ne_zero hx₀, hx₀, by rw [hl]; exact lt_length_of_ne_zero hx₀⟩
    · obtain ⟨hxN, hx1⟩ := TF_odd1 b heven hxn hxo
      obtain ⟨hlN, -⟩ := TF_odd1 b heven hln hlo
      refine ⟨hxN, fun h0 => ?_, hlN⟩
      have he : featSet b x = ∅ := by
        ext f
        rw [mem_featSet, h0, Nat.zero_testBit]
        simp
      rw [he, Finset.card_empty] at hx1
      omega
  exact ⟨x, ys, hxN, hlN, hadj, hnd, TF_span b hconn hx0 hsat⟩

/-- **Walking an Eulerian trail at sharing number at most 1.** Two different tiles share at
most one feature, so each move along the trail deletes exactly the feature between its two
tiles. As in `walk_plays`, `U` lists the edges already walked. -/
theorem walk_plays1 (hsh : Share1 b) :
    ∀ (ys : List ℕ) (B : Board) (x : ℕ) (U : List (Sym2 ℕ)),
      x < b.length → lastTile x ys < b.length →
      (∀ e ∈ pairs x ys, TF b e.1 e.2) → (U ++ edges x ys).Nodup →
      (∀ t f, (tile B t).testBit f =
        ((tile b t).testBit f && !decide (s(t, b.length + f) ∈ U))) →
      ∃ B', Plays B x (evens ys) B' ∧ ∀ t f, (tile B' t).testBit f =
        ((tile b t).testBit f && !decide (s(t, b.length + f) ∈ U ++ edges x ys))
  | [], B, x, U, _, _, _, _, hinv => ⟨B, Plays.nil B x, by simpa [edges] using hinv⟩
  | [a], B, x, U, hx, hlast, hadj, _, _ => by
    exfalso
    have h : TF b x a := hadj (x, a) (by simp [pairs])
    simp only [lastTile] at hlast
    unfold TF at h
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  | a :: e :: rest, B, x, U, hx, hlast, hadj, hnd, hinv => by
    have hxa : TF b x a := hadj (x, a) (by simp [pairs])
    have hae : TF b a e := hadj (a, e) (by simp [pairs])
    unfold TF at hxa hae
    have hNa : b.length ≤ a := by rcases hxa with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
    obtain ⟨w, rfl⟩ : ∃ w, a = b.length + w := ⟨a - b.length, by omega⟩
    have hxw : (tile b x).testBit w = true := by
      rcases hxa with ⟨-, -, h⟩ | ⟨h1, -, -⟩
      · rwa [Nat.add_sub_cancel_left] at h
      · omega
    obtain ⟨heN, hew⟩ : e < b.length ∧ (tile b e).testBit w = true := by
      rcases hae with ⟨h1, -, -⟩ | ⟨h1, -, h⟩
      · omega
      · rw [Nat.add_sub_cancel_left] at h
        exact ⟨h1, h⟩
    have hU' : U ++ edges x ((b.length + w) :: e :: rest) =
        (U ++ [s(x, b.length + w), s(b.length + w, e)]) ++ edges e rest := by
      simp [edges]
    rw [hU'] at hnd
    have hndAB := hnd.sublist (List.sublist_append_left _ _)
    rw [List.nodup_append] at hndAB
    obtain ⟨-, hAB, hdisjU⟩ := hndAB
    have hAU : s(x, b.length + w) ∉ U := fun h => hdisjU _ h _ (by simp) rfl
    have hBU : s(b.length + w, e) ∉ U := fun h => hdisjU _ h _ (by simp) rfl
    have hAneB : s(x, b.length + w) ≠ s(b.length + w, e) := by
      rw [List.nodup_cons, List.mem_singleton] at hAB
      exact hAB.1
    have hlx : (tile B x).testBit w = true := by
      rw [hinv, hxw]
      simp [hAU]
    have hle : (tile B e).testBit w = true := by
      rw [hinv, hew, Sym2.eq_swap]
      simp [hBU]
    have hxe : x ≠ e := by
      rintro rfl
      exact hAneB Sym2.eq_swap
    have hstd : Standard B x e := by
      refine ⟨hxe, fun h0 => ?_⟩
      have hc : (common B x e).testBit w = true := by
        rw [common, Nat.testBit_land, hlx, hle]
        rfl
      rw [h0, Nat.zero_testBit] at hc
      exact Bool.false_ne_true hc
    have hsh' : ∀ f, ((tile B x).testBit f && (tile B e).testBit f) = decide (f = w) := by
      intro f
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hinv, Bool.and_eq_true] at h1 h2
        exact Finset.card_le_one.mp (hsh x e hxe) f
          (Finset.mem_inter.mpr ⟨mem_featSet.mpr h1.1, mem_featSet.mpr h2.1⟩) w
          (Finset.mem_inter.mpr ⟨mem_featSet.mpr hxw, mem_featSet.mpr hew⟩)
      · rintro rfl
        exact ⟨hlx, hle⟩
    have hmem : ∀ t f, s(t, b.length + f) ∈ U ++ [s(x, b.length + w), s(b.length + w, e)] ↔
        (s(t, b.length + f) ∈ U ∨ ((t = x ∨ t = e) ∧ f = w)) := by
      intro t f
      simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        Sym2.eq_iff]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · right; omega
        · right; omega
      · rintro (h | ⟨h1, rfl⟩)
        · exact Or.inl h
        · right
          rcases h1 with rfl | rfl
          · left; left; exact ⟨rfl, rfl⟩
          · right; right; exact ⟨rfl, rfl⟩
    have hinv1 : ∀ t f, (tile (move B x e) t).testBit f =
        ((tile b t).testBit f && !decide (s(t, b.length + f) ∈
          U ++ [s(x, b.length + w), s(b.length + w, e)])) := by
      intro t f
      rw [testBit_move, hsh', hinv, ← Bool.decide_and, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hmem t f]
      tauto
    obtain ⟨B', hp, hinv'⟩ := walk_plays1 hsh rest (move B x e) e
      (U ++ [s(x, b.length + w), s(b.length + w, e)]) heN hlast
      (fun p hp => hadj p (by simp [pairs, hp])) hnd hinv1
    refine ⟨B', Plays.cons hstd hp, ?_⟩
    rw [hU']
    exact hinv'

/-- An Eulerian trail of the structure graph is a solution, at sharing number at most 1. -/
theorem solvable_of_eulerTF (hsh : Share1 b) (h : EulerTF b) : Solvable b := by
  obtain ⟨x, ys, hx, hl, hadj, hnd, hcov⟩ := h
  obtain ⟨B', hp, hinv⟩ := walk_plays1 b hsh ys b x [] hx hl hadj (by rwa [List.nil_append])
    (fun t f => by simp)
  refine ⟨x, evens ys, B', hp, fun t => Nat.eq_of_testBit_eq (fun f => ?_)⟩
  rw [hinv, Nat.zero_testBit, List.nil_append]
  cases hbt : (tile b t).testBit f
  · rfl
  · simp [hcov t f hbt]

end Structure

/-- **Theorem 24 of Alberti et al.** A board with at least one tile in which any two tiles
share at most one feature is solvable without teleports if and only if its structure graph has
an Eulerian trail that starts and ends at tile vertices. -/
theorem theorem24 {b : Board} (hb : b ≠ []) (hsh : Share1 b) : Solvable b ↔ EulerTF b := by
  constructor
  · intro hsol
    obtain ⟨h1, h2, h3⟩ := share1_only_if hsh hsol
    exact eulerTF_of b hb h1 h2 h3
  · exact solvable_of_eulerTF b hsh

/-- **Sharing number at most 1, as a test.** A board in which any two tiles share at most one
feature is solvable without teleports if and only if every feature is on an even number of
tiles, the non-empty tiles are connected, and at most two tiles have an odd number of
features. -/
theorem share1_iff {b : Board} (hsh : Share1 b) :
    Solvable b ↔ (∀ f, holders b f % 2 = 0) ∧
      (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
      oddTiles b ≤ 2 := by
  refine ⟨share1_only_if hsh, fun ⟨h1, h2, h3⟩ => ?_⟩
  by_cases hb : b = []
  · subst hb
    exact ⟨0, [], [], Plays.nil [] 0, fun i => by simp⟩
  · exact solvable_of_eulerTF b hsh (eulerTF_of b hb h1 h2 h3)

/-- No two different tiles share a feature: sharing number 0. -/
def Share0 (b : Board) : Prop := ∀ X Y, X ≠ Y → common b X Y = 0

/-- **Sharing number 0** (the dichotomy after Theorem 4 of `tiles_sharing2.md`): no move is
possible, so the board is solvable without teleports iff all tiles are empty. -/
theorem share0_iff {b : Board} (hsh : Share0 b) : Solvable b ↔ Cleared b := by
  constructor
  · rintro ⟨x, ys, b', hp, hc⟩
    cases hp with
    | nil => exact hc
    | cons hs _ => exact absurd (hsh _ _ hs.1) hs.2
  · intro hc
    exact ⟨0, [], b, Plays.nil b 0, hc⟩

end TilesProof
