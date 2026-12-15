import TilesProof.Theorem2

/-!
# Theorem 7: tiles with at most two features

`research/tiles/tiles_easy_cases.md`, Theorem 7. Suppose every tile has at most 2 features.
Ignoring empty tiles, let `n₁` be the number of tiles with exactly one feature (`n1`). The
board is solvable without teleports if and only if

* (a) there is no tile; or
* (b) there are exactly two tiles and they are equal; or
* (c) every feature is on an even number of tiles, `n₁` is 0 or 2, the tiles are connected
  (any two are linked by a chain of tiles in which consecutive tiles share a feature), and,
  if `n₁ = 0`, the tiles are not all equal.

This file proves the "only if" direction (`theorem7_only_if`), following Section 2 of the note:
after the first move the current tile has at most one feature left, so every later move deletes
exactly one feature. If the first move deletes two, the board is of type (b). Otherwise every
tile takes part in exactly as many moves as it has features, which gives `n₁ ∈ {0, 2}`.
-/

namespace TilesProof

/-- The features of tile `t` of board `b`. -/
def featSet (b : Board) (t : ℕ) : Finset ℕ :=
  (Finset.range (tile b t)).filter (fun f => (tile b t).testBit f = true)

/-- The number of tiles with exactly one feature. -/
def n1 (b : Board) : ℕ :=
  ((Finset.range b.length).filter (fun t => (featSet b t).card = 1)).card

theorem mem_featSet {b : Board} {t f : ℕ} : f ∈ featSet b t ↔ (tile b t).testBit f = true := by
  unfold featSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h), h⟩⟩

theorem tile_eq_of_featSet_eq {b : Board} {x y : ℕ} (h : featSet b x = featSet b y) :
    tile b x = tile b y := by
  apply Nat.eq_of_testBit_eq
  intro f
  have h' : f ∈ featSet b x ↔ f ∈ featSet b y := by rw [h]
  rw [mem_featSet, mem_featSet] at h'
  cases hx : (tile b x).testBit f <;> cases hy : (tile b y).testBit f <;> simp_all

theorem tile_eq_zero_of_featSet {b : Board} {x : ℕ} (h : featSet b x = ∅) : tile b x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro f
  rw [Nat.zero_testBit]
  by_contra hf
  rw [Bool.not_eq_false] at hf
  have hm : f ∈ featSet b x := mem_featSet.mpr hf
  rw [h] at hm
  exact absurd hm (Finset.notMem_empty f)

theorem featSet_nonempty {b : Board} {x : ℕ} (h : tile b x ≠ 0) : (featSet b x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  exact h (tile_eq_zero_of_featSet hne)

theorem featSet_move (b : Board) (x y z : ℕ) :
    featSet (move b x y) z =
      if z = x ∨ z = y then featSet b z \ (featSet b x ∩ featSet b y) else featSet b z := by
  ext f
  rw [mem_featSet, testBit_move]
  by_cases h : z = x ∨ z = y
  · rw [if_pos h, Finset.mem_sdiff, Finset.mem_inter, mem_featSet, mem_featSet, mem_featSet]
    cases (tile b z).testBit f <;> cases (tile b x).testBit f <;>
      cases (tile b y).testBit f <;> simp [h]
  · rw [if_neg h, mem_featSet]
    simp [h]

theorem featSet_move_sub (b : Board) (x y z : ℕ) : featSet (move b x y) z ⊆ featSet b z :=
  fun _ hf => mem_featSet.mpr (testBit_of_testBit_move (mem_featSet.mp hf))

/-- Every consecutive pair of a play is a standard move on the starting board. -/
theorem Plays.pairs_standard {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (hp : Plays b x ys b') : ∀ e ∈ pairs x ys, Standard b e.1 e.2 := by
  induction hp with
  | nil b x => intro e he; simp [pairs] at he
  | @cons b x y ys b' hs hp ih =>
    intro e he
    simp only [pairs, List.mem_cons] at he
    rcases he with rfl | he
    · exact hs
    · obtain ⟨hne, hc⟩ := ih e he
      exact ⟨hne, fun h0 => hc (common_eq_zero_of_le (fun z f h => testBit_of_testBit_move h) h0)⟩

theorem degree_cons (x y : ℕ) (ys : List ℕ) (v : ℕ) :
    degree x (y :: ys) v = degree y ys v + (if v = x ∨ v = y then 1 else 0) := by
  unfold degree
  rw [edges, List.countP_cons]
  by_cases h : v = x ∨ v = y
  · rw [if_pos h, if_pos (by simpa [Sym2.mem_iff] using h)]
  · rw [if_neg h, if_neg (by simpa [Sym2.mem_iff] using h)]

/-- The features deleted by a standard move: at least one. -/
theorem card_inter_pos {b : Board} {x y : ℕ} (hs : Standard b x y) :
    1 ≤ (featSet b x ∩ featSet b y).card := by
  obtain ⟨f, hfx, hfy⟩ := shared_feature hs.2
  exact Finset.card_pos.mpr ⟨f, Finset.mem_inter.mpr ⟨mem_featSet.mpr hfx, mem_featSet.mpr hfy⟩⟩

/-- A move that deletes exactly one feature takes one feature from each of its two tiles. -/
theorem card_featSet_step {b : Board} {x y : ℕ} (hI : (featSet b x ∩ featSet b y).card = 1)
    (v : ℕ) :
    (featSet b v).card = (featSet (move b x y) v).card + (if v = x ∨ v = y then 1 else 0) := by
  rw [featSet_move]
  by_cases hv : v = x ∨ v = y
  · rw [if_pos hv, if_pos hv]
    have hsub : featSet b x ∩ featSet b y ⊆ featSet b v := by
      rcases hv with rfl | rfl
      · exact Finset.inter_subset_left
      · exact Finset.inter_subset_right
    rw [Finset.card_sdiff_of_subset hsub, hI]
    have := Finset.card_le_card hsub
    omega
  · rw [if_neg hv, if_neg hv, Nat.add_zero]

/-- **The count.** If every tile has at most 2 features and the current tile at most 1, every
move of a play deletes exactly one feature, so each tile loses one feature per move it takes
part in. -/
theorem Plays.card_featSet {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (hp : Plays b x ys b') :
    (∀ t, (featSet b t).card ≤ 2) → (featSet b x).card ≤ 1 →
      ∀ v, (featSet b v).card = (featSet b' v).card + degree x ys v := by
  induction hp with
  | nil b x => intro _ _ v; simp [degree, edges]
  | @cons b x y ys b' hs hp ih =>
    intro h2 hx v
    have hI : (featSet b x ∩ featSet b y).card = 1 := by
      have h1 := card_inter_pos hs
      have h2' := Finset.card_le_card
        (Finset.inter_subset_left : featSet b x ∩ featSet b y ⊆ featSet b x)
      omega
    have h2m : ∀ t, (featSet (move b x y) t).card ≤ 2 :=
      fun t => le_trans (Finset.card_le_card (featSet_move_sub b x y t)) (h2 t)
    have hym : (featSet (move b x y) y).card ≤ 1 := by
      have := card_featSet_step hI y
      rw [if_pos (Or.inr rfl)] at this
      have := h2 y
      omega
    rw [card_featSet_step hI v, ih h2m hym v, degree_cons]
    omega

theorem featSet_cleared {b : Board} (hc : Cleared b) (v : ℕ) : featSet b v = ∅ := by
  ext f
  rw [mem_featSet, hc v, Nat.zero_testBit]
  simp

/-- **Theorem 7, "only if".** If every tile has at most 2 features and the board is solvable
without teleports, then (a), (b) or (c) holds. -/
theorem theorem7_only_if {b : Board} (h2 : ∀ t, (featSet b t).card ≤ 2) (hsol : Solvable b) :
    (∀ t, tile b t = 0) ∨
    (∃ X Y, X ≠ Y ∧ tile b X ≠ 0 ∧ tile b X = tile b Y ∧ ∀ Z, Z ≠ X → Z ≠ Y → tile b Z = 0) ∨
    ((∀ f, holders b f % 2 = 0) ∧ (n1 b = 0 ∨ n1 b = 2) ∧
      (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
      (n1 b = 0 → ∃ X Y, tile b X ≠ 0 ∧ tile b Y ≠ 0 ∧ tile b X ≠ tile b Y)) := by
  have heven := even_holders_of_solvable hsol
  obtain ⟨x, ys, b', hp, hc⟩ := hsol
  have hconn : ∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y := by
    have hreach := reach_walk x ys hp.pairs_standard
    intro X Y hX hY
    have hXr := hreach X (List.mem_cons.mpr (hp.visits hc hX))
    have hYr := hreach Y (List.mem_cons.mpr (hp.visits hc hY))
    exact (rtg_symm (fun a c h => h.symm') hXr).trans hYr
  rcases ys with _ | ⟨y, ys⟩
  · left
    cases hp
    exact hc
  have hpd := hp.degree_mod_two
  rcases hp with _ | ⟨hs, hp'⟩
  obtain ⟨f₀, hf₀x, hf₀y⟩ := shared_feature hs.2
  have hx0 : tile b x ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hf₀x; exact absurd hf₀x (by decide)
  have hy0 : tile b y ≠ 0 := fun h0 => by rw [h0, Nat.zero_testBit] at hf₀y; exact absurd hf₀y (by decide)
  have hlenx : x < b.length := lt_length_of_testBit hf₀x
  have hIpos := card_inter_pos hs
  have hIx : featSet b x ∩ featSet b y ⊆ featSet b x := Finset.inter_subset_left
  have hIy : featSet b x ∩ featSet b y ⊆ featSet b y := Finset.inter_subset_right
  have hIle := Finset.card_le_card hIx
  have hx2 := h2 x
  have hy2 := h2 y
  by_cases hI2 : (featSet b x ∩ featSet b y).card = 2
  · -- the first move deletes two features: case (b)
    right; left
    have hxI := Finset.eq_of_subset_of_card_le hIx (by omega)
    have hyI := Finset.eq_of_subset_of_card_le hIy (by have := Finset.card_le_card hIy; omega)
    have hfeq : featSet b x = featSet b y := hxI.symm.trans hyI
    have hym : tile (move b x y) y = 0 := by
      apply tile_eq_zero_of_featSet
      rw [featSet_move, if_pos (Or.inr rfl), hfeq, Finset.inter_self, Finset.sdiff_self]
    have hys : ys = [] := by
      rcases ys with _ | ⟨z, zs⟩
      · rfl
      · exfalso
        rcases hp' with _ | ⟨hs', -⟩
        apply hs'.2
        unfold common
        rw [hym, Nat.zero_and]
    subst hys
    cases hp'
    refine ⟨x, y, hs.1, hx0, tile_eq_of_featSet_eq hfeq, fun Z hZx hZy => ?_⟩
    rw [← tile_move_of_ne hZx hZy]
    exact hc Z
  · -- every move deletes exactly one feature: case (c)
    right; right
    have hI1 : (featSet b x ∩ featSet b y).card = 1 := by omega
    have h2m : ∀ t, (featSet (move b x y) t).card ≤ 2 :=
      fun t => le_trans (Finset.card_le_card (featSet_move_sub b x y t)) (h2 t)
    have hym : (featSet (move b x y) y).card ≤ 1 := by
      have := card_featSet_step hI1 y
      rw [if_pos (Or.inr rfl)] at this
      omega
    have hcard : ∀ v, (featSet b v).card = degree x (y :: ys) v := by
      intro v
      rw [card_featSet_step hI1 v, hp'.card_featSet h2m hym v, featSet_cleared hc v,
        degree_cons]
      simp only [Finset.card_empty]
      omega
    have hn1 : n1 b = 0 ∨ n1 b = 2 := by
      by_cases hxL : x = lastTile x (y :: ys)
      · left
        unfold n1
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv1
        have := hpd v
        rw [← hcard v, hv1, ← hxL] at this
        split_ifs at this <;> omega
      · right
        have hodd : ∀ v, (featSet b v).card = 1 ↔ (v = x ∨ v = lastTile x (y :: ys)) := by
          intro v
          have := hpd v
          rw [← hcard v] at this
          have hv2 := h2 v
          constructor
          · intro hv1
            by_contra hne
            push_neg at hne
            rw [if_neg hne.1, if_neg hne.2, hv1] at this
            omega
          · rintro (rfl | rfl)
            · rw [if_pos rfl, if_neg hxL] at this
              omega
            · rw [if_neg (Ne.symm hxL), if_pos rfl] at this
              omega
        have hL1 := (hodd (lastTile x (y :: ys))).mpr (Or.inr rfl)
        have hLlen : lastTile x (y :: ys) < b.length := by
          obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (featSet b (lastTile x (y :: ys))).card)
          exact lt_length_of_testBit (mem_featSet.mp hf)
        unfold n1
        have hset : (Finset.range b.length).filter (fun t => (featSet b t).card = 1) =
            {x, lastTile x (y :: ys)} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · exact fun h => (hodd v).mp h.2
          · rintro (rfl | rfl)
            · exact ⟨hlenx, (hodd v).mpr (Or.inl rfl)⟩
            · exact ⟨hLlen, hL1⟩
        rw [hset, Finset.card_pair hxL]
    refine ⟨heven, hn1, hconn, fun h0 => ⟨x, y, hx0, hy0, fun hxy => ?_⟩⟩
    have hfeq : featSet b x = featSet b y := by
      unfold featSet; rw [hxy]
    have hx1 : (featSet b x).card ≠ 1 := by
      intro h1
      unfold n1 at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_range.mpr hlenx) h1
    rw [← hfeq, Finset.inter_self] at hI1
    exact hx1 hI1

/-! ## The "if" direction

Section 2 of the note: the multigraph `Φ` whose vertices are the features and whose edges are
the tiles has an Euler trail, and walking its edges in order is a play. In Lean the trail is
taken in the graph `TF` that subdivides `Φ`: vertex `t < b.length` is tile `t`, vertex
`b.length + f` is feature `f`, and each tile is joined to its features. A trail of `TF`
alternates between tiles and features, and every move deletes exactly the feature between its
two tiles (`walk_plays`). -/

section EulerExists

open Classical

variable {n : ℕ} {H : ℕ → ℕ → Prop}

/-- **Euler's theorem for trails, existence form.** If at most two vertices have odd degree,
there is a trail through every edge at each of its vertices that either starts and ends at
`x₀` or runs between two vertices of odd degree. -/
theorem exists_euler_trail (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n) (x₀ : ℕ)
    (hodd : ((Finset.range n).filter
      (fun X => ((Finset.range n).filter (H X)).card % 2 = 1)).card ≤ 2) :
    ∃ x ys, (∀ e ∈ pairs x ys, H e.1 e.2) ∧ (edges x ys).Nodup ∧
      ((x = x₀ ∧ lastTile x ys = x₀) ∨
        (x < n ∧ ((Finset.range n).filter (H x)).card % 2 = 1 ∧
          lastTile x ys < n ∧ ((Finset.range n).filter (H (lastTile x ys))).card % 2 = 1)) ∧
      ∀ v ∈ x :: ys, ∀ w, H v w → s(v, w) ∈ edges x ys := by
  obtain ⟨x, ys, hends, hadj, hnd, hpar⟩ : ∃ x ys,
      ((x = x₀ ∧ lastTile x ys = x₀) ∨
        (x < n ∧ ((Finset.range n).filter (H x)).card % 2 = 1 ∧
          lastTile x ys < n ∧ ((Finset.range n).filter (H (lastTile x ys))).card % 2 = 1)) ∧
      (∀ e ∈ pairs x ys, H e.1 e.2) ∧ (edges x ys).Nodup ∧
      ∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 =
        (edges x ys).countP (fun e => decide (z ∈ e)) % 2 := by
    by_cases hall : ∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 = 0
    · exact ⟨x₀, [], Or.inl ⟨rfl, rfl⟩, by simp [pairs], by simp [edges],
        fun z hz => by rw [hall z hz]; simp [edges]⟩
    · push_neg at hall
      obtain ⟨a, ha, hodd_a⟩ := hall
      have hodd_a' : ((Finset.range n).filter (H a)).card % 2 = 1 := by omega
      obtain ⟨qs, h1, h2, -, h4⟩ := walk_until_stuck hirr hlt [] a (n.choose 2) []
        (by omega) (by simp [pairs]) (by simp [edges]) (by simp)
      simp only [List.nil_append] at h1 h2 h4
      have hz_card := card_nbrs_split hsymm hlt (L₁ := []) (by simp) (trail_edge h1) (by simp)
        h2 (by simp) h4
      rw [List.countP_nil, Nat.zero_add] at hz_card
      have hP := countP_edges_mod_two a qs (ne_of_adj hirr h1) (lastTile a qs)
      rw [if_pos rfl] at hP
      by_cases hza : lastTile a qs = a
      · exfalso
        rw [if_pos hza] at hP
        have : ((Finset.range n).filter (H (lastTile a qs))).card % 2 = 0 := by omega
        rw [hza] at this
        omega
      rw [if_neg hza] at hP
      have hzodd : ((Finset.range n).filter (H (lastTile a qs))).card % 2 = 1 := by omega
      have hqs : qs ≠ [] := fun h => hza (by rw [h]; rfl)
      have hzn : lastTile a qs < n := mem_lt_of_adj hlt a qs h1 _ (lastTile_mem a hqs)
      have hO : ∀ w, w < n → ((Finset.range n).filter (H w)).card % 2 = 1 →
          w = a ∨ w = lastTile a qs := by
        have hsub : ({a, lastTile a qs} : Finset ℕ) ⊆ (Finset.range n).filter
            (fun X => ((Finset.range n).filter (H X)).card % 2 = 1) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_filter, Finset.mem_range]
          rcases hw with h | h <;> rw [h]
          · exact ⟨ha, hodd_a'⟩
          · exact ⟨hzn, hzodd⟩
        have hcard : ({a, lastTile a qs} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hza)
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hodd)
        intro w hw hwo
        have hmem : w ∈ (Finset.range n).filter
            (fun X => ((Finset.range n).filter (H X)).card % 2 = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hwo⟩
        rw [← heq] at hmem
        simpa using hmem
      refine ⟨a, qs, Or.inr ⟨ha, hodd_a', hzn, hzodd⟩, h1, h2, fun w hw => ?_⟩
      have hPw := countP_edges_mod_two a qs (ne_of_adj hirr h1) w
      by_cases hwa : w = a
      · have hwz : w ≠ lastTile a qs := fun h => hza (h.symm.trans hwa)
        rw [if_pos hwa, if_neg hwz] at hPw
        rw [hwa, hodd_a']
        rw [hwa] at hPw
        omega
      · by_cases hwz : w = lastTile a qs
        · rw [if_neg hwa, if_pos hwz] at hPw
          rw [hwz, hzodd]
          rw [hwz] at hPw
          omega
        · rw [if_neg hwa, if_neg hwz] at hPw
          have : ((Finset.range n).filter (H w)).card % 2 ≠ 1 := fun h => by
            rcases hO w hw h with h' | h'
            · exact hwa h'
            · exact hwz h'
          omega
  obtain ⟨ys', hadj', hnd', hlast, hsat⟩ :=
    trail_aux hsymm hirr hlt (n.choose 2) x ys (by omega) hadj hnd hpar
  refine ⟨x, ys', hadj', hnd', ?_, hsat⟩
  rw [hlast]
  exact hends

end EulerExists

theorem tile_le_sum : ∀ (b : Board) (i : ℕ), tile b i ≤ b.sum
  | [], i => by simp
  | t :: ts, 0 => by simp
  | t :: ts, i + 1 => by
    rw [tile_cons_succ, List.sum_cons]
    have := tile_le_sum ts i
    omega

theorem feat_lt_sum {b : Board} {t f : ℕ} (h : (tile b t).testBit f = true) : f < b.sum :=
  lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h))
    (tile_le_sum b t)

theorem ne_zero_of_testBit {b : Board} {t f : ℕ} (h : (tile b t).testBit f = true) :
    tile b t ≠ 0 := fun h0 => by
  rw [h0, Nat.zero_testBit] at h
  exact absurd h (by decide)

theorem lt_length_of_ne_zero {b : Board} {t : ℕ} (h : tile b t ≠ 0) : t < b.length := by
  by_contra hl
  exact h (tile_of_le b t (by omega))

/-- A tile with at most two features that carries the different features `p` and `q` carries
no other feature. -/
theorem eq_or_eq_of_two {b : Board} (h2 : ∀ t, (featSet b t).card ≤ 2) {t p q f : ℕ}
    (hpq : p ≠ q) (hp : (tile b t).testBit p = true) (hq : (tile b t).testBit q = true)
    (hf : (tile b t).testBit f = true) : f = p ∨ f = q := by
  by_contra hne
  push_neg at hne
  have hsub : ({f, p, q} : Finset ℕ) ⊆ featSet b t := by
    intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with h | h | h <;> rw [h] <;> exact mem_featSet.mpr ‹_›
  have h3 : ({f, p, q} : Finset ℕ).card = 3 :=
    Finset.card_eq_three.mpr ⟨f, p, q, hne.1, hne.2, hpq, rfl⟩
  have := Finset.card_le_card hsub
  have := h2 t
  omega

/-- Every other vertex of a walk that alternates between tiles and features: its tiles after
the first. -/
def evens : List ℕ → List ℕ
  | _ :: e :: rest => e :: evens rest
  | _ => []

section IfDirection

open Classical

variable (b : Board)

/-- The graph of tiles and features: vertex `t < b.length` is tile `t`, vertex `b.length + f` is
feature `f`, and every tile is joined to each of its features. -/
def TF (u v : ℕ) : Prop :=
  (u < b.length ∧ b.length ≤ v ∧ (tile b u).testBit (v - b.length) = true) ∨
  (v < b.length ∧ b.length ≤ u ∧ (tile b v).testBit (u - b.length) = true)

theorem TF_symm : ∀ u w, TF b u w → TF b w u := fun u w h => by
  unfold TF at h ⊢
  exact h.symm

theorem TF_irr : ∀ u, ¬ TF b u u := fun u h => by
  unfold TF at h
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> omega

theorem TF_lt : ∀ u w, TF b u w → u < b.length + b.sum ∧ w < b.length + b.sum := by
  intro u w h
  unfold TF at h
  rcases h with ⟨hu, hw, hb⟩ | ⟨hw, hu, hb⟩
  · have := feat_lt_sum hb; omega
  · have := feat_lt_sum hb; omega

theorem TF_tile {t f : ℕ} (h : (tile b t).testBit f = true) : TF b t (b.length + f) :=
  Or.inl ⟨lt_length_of_testBit h, by omega, by rwa [Nat.add_sub_cancel_left]⟩

theorem TF_tile' {t f : ℕ} (h : (tile b t).testBit f = true) : TF b (b.length + f) t :=
  Or.inr ⟨lt_length_of_testBit h, by omega, by rwa [Nat.add_sub_cancel_left]⟩

/-- The degree of a tile in `TF` is its number of features. -/
theorem TF_deg_tile {t : ℕ} (ht : t < b.length) :
    ((Finset.range (b.length + b.sum)).filter (TF b t)).card = (featSet b t).card := by
  have heq : (Finset.range (b.length + b.sum)).filter (TF b t) =
      (featSet b t).image (b.length + ·) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, mem_featSet, TF]
    constructor
    · rintro ⟨-, ⟨-, hNv, hb⟩ | ⟨hvN, hNt, -⟩⟩
      · exact ⟨v - b.length, hb, by omega⟩
      · omega
    · rintro ⟨f, hf, rfl⟩
      have := feat_lt_sum hf
      refine ⟨by omega, Or.inl ⟨ht, by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel_left]
      exact hf
  rw [heq, Finset.card_image_of_injective _ (add_right_injective b.length)]

/-- The degree of a feature in `TF` is the number of tiles that carry it. -/
theorem TF_deg_feat (f : ℕ) :
    ((Finset.range (b.length + b.sum)).filter (TF b (b.length + f))).card = holders b f := by
  unfold holders
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, TF]
  constructor
  · rintro ⟨-, ⟨h1, -, -⟩ | ⟨htN, -, hb⟩⟩
    · omega
    · rw [Nat.add_sub_cancel_left] at hb
      exact ⟨htN, hb⟩
  · rintro ⟨htN, hb⟩
    refine ⟨by omega, Or.inr ⟨htN, by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact hb

/-- The vertices of odd degree in `TF` are the tiles with exactly one feature. -/
theorem TF_odd (h2 : ∀ t, (featSet b t).card ≤ 2) (heven : ∀ f, holders b f % 2 = 0) {v : ℕ}
    (hv : v < b.length + b.sum)
    (hodd : ((Finset.range (b.length + b.sum)).filter (TF b v)).card % 2 = 1) :
    v < b.length ∧ (featSet b v).card = 1 := by
  by_cases hvN : v < b.length
  · rw [TF_deg_tile b hvN] at hodd
    have := h2 v
    exact ⟨hvN, by omega⟩
  · exfalso
    obtain ⟨f, rfl⟩ : ∃ f, v = b.length + f := ⟨v - b.length, by omega⟩
    rw [TF_deg_feat b f] at hodd
    have := heven f
    omega

theorem TF_odd_card (h2 : ∀ t, (featSet b t).card ≤ 2) (heven : ∀ f, holders b f % 2 = 0)
    (hn1 : n1 b ≤ 2) :
    ((Finset.range (b.length + b.sum)).filter
      (fun X => ((Finset.range (b.length + b.sum)).filter (TF b X)).card % 2 = 1)).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) hn1
  intro v hv
  rw [Finset.mem_filter, Finset.mem_range] at hv
  obtain ⟨hvN, h1⟩ := TF_odd b h2 heven hv.1 hv.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvN, h1⟩

/-- A trail of `TF` from a non-empty tile, through every edge at each of its vertices, uses
every edge of `TF` when the tiles are connected. -/
theorem TF_span
    (hconn : ∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y)
    {x : ℕ} {ys : List ℕ} (hx : tile b x ≠ 0)
    (hsat : ∀ v ∈ x :: ys, ∀ w, TF b v w → s(v, w) ∈ edges x ys) :
    ∀ t f, (tile b t).testBit f = true → s(t, b.length + f) ∈ edges x ys := by
  have key : ∀ w, Relation.ReflTransGen (Standard b) x w → w ∈ x :: ys := by
    intro w hw
    induction hw with
    | refl => exact List.mem_cons_self
    | @tail u v _ huv ih =>
      obtain ⟨g, hg1, hg2⟩ := shared_feature huv.2
      have e1 := hsat _ ih _ (TF_tile b hg1)
      have hmid : b.length + g ∈ x :: ys := mem_of_mem_edges e1 _ (Sym2.mem_mk_right _ _)
      have e2 := hsat _ hmid _ (TF_tile' b hg2)
      exact mem_of_mem_edges e2 _ (Sym2.mem_mk_right _ _)
  intro t f hf
  exact hsat t (key t (hconn x t hx (ne_zero_of_testBit hf))) _ (TF_tile b hf)

/-- **Walking a trail of `TF`.** Along a trail that alternates tiles and features, from tile
`x` to a tile, the moves between consecutive tiles are standard and each deletes exactly the
feature between them, provided the first move does (true when `x` has one feature, or when
the second tile has other features than `x`). `U` lists the edges already walked: a feature
is still on a tile exactly when the edge between them has not been walked. -/
theorem walk_plays (h2 : ∀ t, (featSet b t).card ≤ 2) :
    ∀ (ys : List ℕ) (B : Board) (x : ℕ) (U : List (Sym2 ℕ)),
      x < b.length → lastTile x ys < b.length →
      (∀ e ∈ pairs x ys, TF b e.1 e.2) → (U ++ edges x ys).Nodup →
      (∀ t f, (tile B t).testBit f =
        ((tile b t).testBit f && !decide (s(t, b.length + f) ∈ U))) →
      (∀ a e rest, ys = a :: e :: rest → ∀ f, (tile B x).testBit f = true →
        (tile B e).testBit f = true → b.length + f = a) →
      ∃ B', Plays B x (evens ys) B' ∧ ∀ t f, (tile B' t).testBit f =
        ((tile b t).testBit f && !decide (s(t, b.length + f) ∈ U ++ edges x ys))
  | [], B, x, U, _, _, _, _, hinv, _ => ⟨B, Plays.nil B x, by simpa [edges] using hinv⟩
  | [a], B, x, U, hx, hlast, hadj, _, _, _ => by
    exfalso
    have h : TF b x a := hadj (x, a) (by simp [pairs])
    simp only [lastTile] at hlast
    unfold TF at h
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  | a :: e :: rest, B, x, U, hx, hlast, hadj, hnd, hinv, hfirst => by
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
    have hsh : ∀ f, ((tile B x).testBit f && (tile B e).testBit f) = decide (f = w) := by
      intro f
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have := hfirst _ e rest rfl f h1 h2
        omega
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
      rw [testBit_move, hsh, hinv, ← Bool.decide_and, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hmem t f]
      tauto
    have hfirst1 : ∀ a' e' rest', rest = a' :: e' :: rest' → ∀ f,
        (tile (move B x e) e).testBit f = true → (tile (move B x e) e').testBit f = true →
          b.length + f = a' := by
      intro a' e' rest' hrest f hf1 _
      subst hrest
      have hea : TF b e a' := hadj (e, a') (by simp [pairs])
      unfold TF at hea
      have hNa' : b.length ≤ a' := by rcases hea with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
      obtain ⟨w', rfl⟩ : ∃ w', a' = b.length + w' := ⟨a' - b.length, by omega⟩
      have hew' : (tile b e).testBit w' = true := by
        rcases hea with ⟨-, -, h⟩ | ⟨h1, -, -⟩
        · rwa [Nat.add_sub_cancel_left] at h
        · omega
      have hww : w ≠ w' := by
        rintro rfl
        have hin : s(e, b.length + w) ∈ edges e ((b.length + w) :: e' :: rest') := by
          simp [edges]
        rw [List.nodup_append] at hnd
        exact hnd.2.2 _ (by simp [Sym2.eq_swap]) _ hin rfl
      rw [hinv1] at hf1
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf1
      rcases eq_or_eq_of_two h2 hww hew hew' hf1.1 with rfl | rfl
      · exfalso
        apply hf1.2
        simp [Sym2.eq_swap]
      · rfl
    obtain ⟨B', hp, hinv'⟩ := walk_plays h2 rest (move B x e) e
      (U ++ [s(x, b.length + w), s(b.length + w, e)]) heN hlast
      (fun p hp => hadj p (by simp [pairs, hp])) hnd hinv1 hfirst1
    refine ⟨B', Plays.cons hstd hp, ?_⟩
    rw [hU']
    exact hinv'

/-- In a closed trail of `TF` whose tiles all have two features, if some tile on it has other
features than the first tile, then some tile on it is followed by a tile with other features:
cut there. -/
theorem good_split (h2 : ∀ t, (featSet b t).card ≤ 2) (hno1 : ∀ t, (featSet b t).card ≠ 1) :
    ∀ (ys : List ℕ) (x : ℕ), x < b.length → (∀ e ∈ pairs x ys, TF b e.1 e.2) →
      (∃ Y ∈ ys, Y < b.length ∧ featSet b Y ≠ featSet b x) →
      ∃ l₁ a e rest, ys = l₁ ++ a :: e :: rest ∧ lastTile x l₁ < b.length ∧
        ∀ f, (tile b (lastTile x l₁)).testBit f = true → (tile b e).testBit f = true →
          b.length + f = a
  | [], _, _, _, ⟨Y, hY, _⟩ => by simp at hY
  | [a], x, hx, hadj, ⟨Y, hY, hYN, _⟩ => by
    exfalso
    rw [List.mem_singleton] at hY
    subst hY
    have h : TF b x Y := hadj (x, Y) (by simp [pairs])
    unfold TF at h
    rcases h with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  | a :: e :: rest, x, hx, hadj, ⟨Y, hY, hYN, hYx⟩ => by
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
    by_cases hex : featSet b e = featSet b x
    · -- `e` looks like `x`: the change comes later
      have hY' : Y ∈ rest := by
        rcases List.mem_cons.mp hY with h | h
        · omega
        rcases List.mem_cons.mp h with h | h
        · exact absurd (h ▸ hex) hYx
        · exact h
      obtain ⟨l₁, a', e', rest', h1, h2', h3⟩ := good_split h2 hno1 rest e heN
        (fun p hp => hadj p (by simp [pairs, hp])) ⟨Y, hY', hYN, by rw [hex]; exact hYx⟩
      refine ⟨(b.length + w) :: e :: l₁, a', e', rest', by rw [h1]; rfl, h2', h3⟩
    · -- cut before the first move
      refine ⟨[], b.length + w, e, rest, rfl, hx, fun f hf1 hf2 => ?_⟩
      simp only [lastTile] at hf1
      by_contra hfw
      have hfw' : f ≠ w := fun h => hfw (by rw [h])
      apply hex
      have hx2 : ∀ g, (tile b x).testBit g = true ↔ g = f ∨ g = w :=
        fun g => ⟨fun hg => eq_or_eq_of_two h2 hfw' hf1 hxw hg,
          by rintro (rfl | rfl) <;> assumption⟩
      have he2 : ∀ g, (tile b e).testBit g = true ↔ g = f ∨ g = w :=
        fun g => ⟨fun hg => eq_or_eq_of_two h2 hfw' hf2 hew hg,
          by rintro (rfl | rfl) <;> assumption⟩
      ext g
      rw [mem_featSet, mem_featSet, hx2, he2]

end IfDirection

section Theorem7

open Classical

/-- **Theorem 7, "if", case (c).** Take an Euler trail of `TF`. If its first tile has one
feature, walk it as it is; otherwise it is closed, and it is cut where a tile is followed by a
tile with other features (the note's rotation). -/
theorem theorem7_if_c {b : Board} (h2 : ∀ t, (featSet b t).card ≤ 2)
    (heven : ∀ f, holders b f % 2 = 0) (hn1 : n1 b = 0 ∨ n1 b = 2)
    (hconn : ∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y)
    (hne : n1 b = 0 → ∃ X Y, tile b X ≠ 0 ∧ tile b Y ≠ 0 ∧ tile b X ≠ tile b Y) :
    Solvable b := by
  have hzero : ∀ t, tile b t = 0 → featSet b t = ∅ := fun t h0 => by
    ext f
    rw [mem_featSet, h0, Nat.zero_testBit]
    simp
  have hn1le : n1 b ≤ 2 := by rcases hn1 with h | h <;> rw [h] <;> decide
  obtain ⟨x₀, hx₀0, hx₀1⟩ : ∃ x₀, tile b x₀ ≠ 0 ∧ (n1 b = 2 → (featSet b x₀).card = 1) := by
    rcases hn1 with h0 | h2'
    · obtain ⟨X, -, hX, -, -⟩ := hne h0
      exact ⟨X, hX, fun h => by omega⟩
    · have hpos : 0 < ((Finset.range b.length).filter (fun t => (featSet b t).card = 1)).card := by
        unfold n1 at h2'
        omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at ha
      refine ⟨a, fun h0 => ?_, fun _ => ha.2⟩
      have := ha.2
      rw [hzero a h0, Finset.card_empty] at this
      omega
  obtain ⟨x, ys, hadj, hnd, hends, hsat⟩ := exists_euler_trail (TF_symm b) (TF_irr b) (TF_lt b)
    x₀ (TF_odd_card b h2 heven hn1le)
  have hstart : x < b.length ∧ tile b x ≠ 0 ∧ lastTile x ys < b.length := by
    rcases hends with ⟨rfl, hl⟩ | ⟨hxn, hxo, hln, hlo⟩
    · exact ⟨lt_length_of_ne_zero hx₀0, hx₀0, by rw [hl]; exact lt_length_of_ne_zero hx₀0⟩
    · obtain ⟨hxN, hx1⟩ := TF_odd b h2 heven hxn hxo
      obtain ⟨hlN, -⟩ := TF_odd b h2 heven hln hlo
      refine ⟨hxN, fun h0 => ?_, hlN⟩
      rw [hzero x h0, Finset.card_empty] at hx1
      omega
  obtain ⟨hxN, hx0, hlN⟩ := hstart
  have hcov := TF_span b hconn hx0 hsat
  -- walking a trail of `TF` that has a good first move clears the board
  have finish : ∀ (x' : ℕ) (ys' : List ℕ), x' < b.length → lastTile x' ys' < b.length →
      (∀ e ∈ pairs x' ys', TF b e.1 e.2) → (edges x' ys').Nodup →
      (∀ t f, (tile b t).testBit f = true → s(t, b.length + f) ∈ edges x' ys') →
      (∀ a e rest, ys' = a :: e :: rest → ∀ f, (tile b x').testBit f = true →
        (tile b e).testBit f = true → b.length + f = a) → Solvable b := by
    intro x' ys' hx' hl' hadj' hnd' hcov' hfirst'
    obtain ⟨B', hp, hinv⟩ := walk_plays b h2 ys' b x' [] hx' hl' hadj'
      (by rwa [List.nil_append]) (fun t f => by simp) hfirst'
    refine ⟨x', evens ys', B', hp, fun t => Nat.eq_of_testBit_eq (fun f => ?_)⟩
    rw [hinv, Nat.zero_testBit, List.nil_append]
    cases hbt : (tile b t).testBit f
    · rfl
    · simp [hcov' t f hbt]
  by_cases hx1 : (featSet b x).card = 1
  · -- the first tile has one feature: walk the trail as it is
    refine finish x ys hxN hlN hadj hnd hcov (fun a e rest hys f hf _ => ?_)
    subst hys
    have hxa : TF b x a := hadj (x, a) (by simp [pairs])
    unfold TF at hxa
    rcases hxa with ⟨-, hNa, hxw⟩ | ⟨-, h1, -⟩
    · have := Finset.card_le_one.mp (le_of_eq hx1) f (mem_featSet.mpr hf) _ (mem_featSet.mpr hxw)
      omega
    · omega
  · -- otherwise the trail is closed and no tile has one feature
    have hclosed : x = x₀ ∧ lastTile x ys = x₀ := by
      rcases hends with h | ⟨hxn, hxo, -, -⟩
      · exact h
      · exact absurd (TF_odd b h2 heven hxn hxo).2 hx1
    obtain ⟨rfl, hlast⟩ := hclosed
    have hn10 : n1 b = 0 := by
      rcases hn1 with h | h
      · exact h
      · exact absurd (hx₀1 h) hx1
    have hno1 : ∀ t, (featSet b t).card ≠ 1 := by
      intro t ht
      obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (featSet b t).card)
      have htN := lt_length_of_testBit (mem_featSet.mp hf)
      unfold n1 at hn10
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn10
      exact hn10 (Finset.mem_range.mpr htN) ht
    obtain ⟨X, Y, hX, hY, hXY⟩ := hne hn10
    have hmemZ : ∀ Z, tile b Z ≠ 0 → Z ∈ x :: ys := by
      intro Z hZ
      obtain ⟨f, hf⟩ := featSet_nonempty hZ
      exact mem_of_mem_edges (hcov Z f (mem_featSet.mp hf)) _ (Sym2.mem_mk_left _ _)
    have hdiff : ∃ Z ∈ ys, Z < b.length ∧ featSet b Z ≠ featSet b x := by
      by_cases hXx : featSet b X = featSet b x
      · have hYx : featSet b Y ≠ featSet b x := fun h =>
          hXY (tile_eq_of_featSet_eq (hXx.trans h.symm))
        rcases List.mem_cons.mp (hmemZ Y hY) with h | h
        · exact absurd (by rw [h]) hYx
        · exact ⟨Y, h, lt_length_of_ne_zero hY, hYx⟩
      · rcases List.mem_cons.mp (hmemZ X hX) with h | h
        · exact absurd (by rw [h]) hXx
        · exact ⟨X, h, lt_length_of_ne_zero hX, hXx⟩
    obtain ⟨l₁, a, e, rest, hys, hl₁, hgood⟩ := good_split b h2 hno1 ys x hxN hadj hdiff
    have hl₂ : lastTile (lastTile x l₁) (a :: e :: rest) = x := by
      rw [← lastTile_append, ← hys]
      exact hlast
    have hpairs : pairs x ys = pairs x l₁ ++ pairs (lastTile x l₁) (a :: e :: rest) := by
      rw [hys, pairs_append]
    have hedges : edges x ys = edges x l₁ ++ edges (lastTile x l₁) (a :: e :: rest) := by
      rw [hys, edges_append]
    have hpairs' : pairs (lastTile x l₁) ((a :: e :: rest) ++ l₁) =
        pairs (lastTile x l₁) (a :: e :: rest) ++ pairs x l₁ := by
      rw [pairs_append, hl₂]
    have hedges' : edges (lastTile x l₁) ((a :: e :: rest) ++ l₁) =
        edges (lastTile x l₁) (a :: e :: rest) ++ edges x l₁ := by
      rw [edges_append, hl₂]
    have hperm : (edges (lastTile x l₁) ((a :: e :: rest) ++ l₁)).Perm (edges x ys) := by
      rw [hedges', hedges]
      exact List.perm_append_comm
    refine finish (lastTile x l₁) ((a :: e :: rest) ++ l₁) hl₁ ?_ ?_ ?_ ?_ ?_
    · rw [lastTile_append, hl₂]
      exact hl₁
    · intro p hp
      rw [hpairs', List.mem_append] at hp
      apply hadj
      rw [hpairs, List.mem_append]
      tauto
    · exact hperm.nodup_iff.mpr hnd
    · intro t f hf
      exact hperm.mem_iff.mpr (hcov t f hf)
    · intro a' e' rest' h f hf1 hf2
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact hgood f hf1 hf2

/-- **Theorem 7, "if".** -/
theorem theorem7_if {b : Board} (h2 : ∀ t, (featSet b t).card ≤ 2)
    (h : (∀ t, tile b t = 0) ∨
      (∃ X Y, X ≠ Y ∧ tile b X ≠ 0 ∧ tile b X = tile b Y ∧ ∀ Z, Z ≠ X → Z ≠ Y → tile b Z = 0) ∨
      ((∀ f, holders b f % 2 = 0) ∧ (n1 b = 0 ∨ n1 b = 2) ∧
        (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
        (n1 b = 0 → ∃ X Y, tile b X ≠ 0 ∧ tile b Y ≠ 0 ∧ tile b X ≠ tile b Y))) :
    Solvable b := by
  rcases h with h | ⟨X, Y, hXY, hX, heq, hZ⟩ | ⟨heven, hn1, hconn, hne⟩
  · exact ⟨0, [], b, Plays.nil b 0, h⟩
  · have hc : common b X Y = tile b X := by
      unfold common
      rw [← heq, Nat.and_self]
    refine ⟨X, [Y], move b X Y, Plays.cons ⟨hXY, by rw [hc]; exact hX⟩ (Plays.nil _ _),
      fun Z => ?_⟩
    rw [tile_move, hc]
    split_ifs with hZ'
    · rcases hZ' with h | h <;> rw [h]
      · exact Nat.xor_self _
      · rw [← heq]
        exact Nat.xor_self _
    · exact hZ Z (fun h => hZ' (Or.inl h)) (fun h => hZ' (Or.inr h))
  · exact theorem7_if_c h2 heven hn1 hconn hne

/-- **Theorem 7** (`research/tiles/tiles_easy_cases.md`). If every tile has at most 2
features, the board is solvable without teleports if and only if (a) every tile is empty, or
(b) exactly two tiles are non-empty and they are equal, or (c) every feature is on an even
number of tiles, the number `n₁` of tiles with exactly one feature is 0 or 2, the non-empty
tiles are connected through shared features, and if `n₁ = 0` they are not all equal. -/
theorem theorem7 {b : Board} (h2 : ∀ t, (featSet b t).card ≤ 2) :
    Solvable b ↔
      ((∀ t, tile b t = 0) ∨
      (∃ X Y, X ≠ Y ∧ tile b X ≠ 0 ∧ tile b X = tile b Y ∧ ∀ Z, Z ≠ X → Z ≠ Y → tile b Z = 0) ∨
      ((∀ f, holders b f % 2 = 0) ∧ (n1 b = 0 ∨ n1 b = 2) ∧
        (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
        (n1 b = 0 → ∃ X Y, tile b X ≠ 0 ∧ tile b Y ≠ 0 ∧ tile b X ≠ tile b Y))) :=
  ⟨theorem7_only_if h2, theorem7_if h2⟩

end Theorem7

end TilesProof
