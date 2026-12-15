import TilesProof.Euler

/-!
# Theorem 2: every feature on exactly two tiles

`research/tiles/tiles_np_complete.md`, Section 4.1. Let every feature be on exactly two tiles
(or none). Let `S` be the graph on the tiles in which two different tiles are adjacent when
they share a feature; this is exactly `Standard b`, the relation "a move between them is a
standard move on the starting board". Then the board is solvable without teleports if and only
if `S` is connected on the non-empty tiles and has at most two vertices of odd degree
(`theorem2`).

The "if" direction walks along a trail of `S` through all its edges. That needs Euler's theorem
for trails, not only for closed trails (`trail_aux`): Hierholzer's procedure of `Euler.lean`,
with the invariant that every vertex has the same degree parity in `S` and in the trail.
-/

namespace TilesProof

open Classical

section EulerTrail

variable {n : ℕ} {H : ℕ → ℕ → Prop}

/-- **Parity, general form.** If every vertex has the same degree parity in `H` and in the list
of edges `T`, a nonempty walk along edges of `H` that are not in `T` can only get stuck where it
started. -/
theorem stuck_at_start (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n) {T : List (Sym2 ℕ)}
    (hTedge : ∀ e ∈ T, ∃ a b, e = s(a, b) ∧ H a b) (hTnd : T.Nodup)
    (hpar : ∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 =
      T.countP (fun e => decide (z ∈ e)) % 2)
    {u : ℕ} {ps : List ℕ} (hne : ps ≠ [])
    (hadj : ∀ e ∈ pairs u ps, H e.1 e.2) (hnd : (edges u ps).Nodup)
    (hdisj : ∀ e ∈ edges u ps, e ∉ T)
    (hst : ∀ w, H (lastTile u ps) w →
      s(lastTile u ps, w) ∈ T ∨ s(lastTile u ps, w) ∈ edges u ps) :
    lastTile u ps = u := by
  by_contra hzu
  have hzn : lastTile u ps < n := mem_lt_of_adj hlt u ps hadj _ (lastTile_mem u hne)
  have hsplit := card_nbrs_split hsymm hlt hTedge (trail_edge hadj) hTnd hnd hdisj hst
  have hT := hpar _ hzn
  have hP := countP_edges_mod_two u ps (ne_of_adj hirr hadj) (lastTile u ps)
  rw [if_neg hzu, if_pos rfl] at hP
  rw [hsplit] at hT
  omega

/-- Splice a closed walk into a trail at one of its vertices; the ends stay the same. -/
theorem splice_open {x : ℕ} {ys : List ℕ} (hTadj : ∀ e ∈ pairs x ys, H e.1 e.2)
    {u : ℕ} (hu : u ∈ x :: ys) {cs : List ℕ} (hadj : ∀ e ∈ pairs u cs, H e.1 e.2)
    (hc : lastTile u cs = u) :
    ∃ ys', ys'.length = ys.length + cs.length ∧ (∀ e ∈ pairs x ys', H e.1 e.2) ∧
      (edges x ys').Perm (edges u cs ++ edges x ys) ∧ lastTile x ys' = lastTile x ys := by
  obtain ⟨l₁, l₂, rfl, hl₁⟩ : ∃ l₁ l₂, ys = l₁ ++ l₂ ∧ lastTile x l₁ = u := by
    rw [List.mem_cons] at hu
    rcases hu with hu | hu
    · exact ⟨[], ys, rfl, hu.symm⟩
    · obtain ⟨s, t, hst⟩ := List.append_of_mem hu
      exact ⟨s ++ [u], t, by rw [hst]; simp, by rw [lastTile_append]; rfl⟩
  refine ⟨l₁ ++ (cs ++ l₂), by simp only [List.length_append]; omega, ?_, ?_, ?_⟩
  · intro e he
    rw [pairs_append, hl₁, pairs_append, hc, List.mem_append, List.mem_append] at he
    rcases he with he | he | he
    · exact hTadj e (by rw [pairs_append, List.mem_append]; exact Or.inl he)
    · exact hadj e he
    · exact hTadj e (by rw [pairs_append, hl₁, List.mem_append]; exact Or.inr he)
  · rw [edges_append x l₁ (cs ++ l₂), hl₁, edges_append u cs l₂, hc, edges_append x l₁ l₂,
      hl₁, ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · rw [lastTile_append x l₁ (cs ++ l₂), hl₁, lastTile_append u cs l₂, hc,
      lastTile_append x l₁ l₂, hl₁]

/-- One round of Hierholzer's procedure for trails. -/
theorem trail_step (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n) {x : ℕ} {ys : List ℕ}
    (hadj : ∀ e ∈ pairs x ys, H e.1 e.2) (hnd : (edges x ys).Nodup)
    (hpar : ∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 =
      (edges x ys).countP (fun e => decide (z ∈ e)) % 2) :
    (∀ v ∈ x :: ys, ∀ w, H v w → s(v, w) ∈ edges x ys) ∨
    ∃ ys', ys.length < ys'.length ∧ (∀ e ∈ pairs x ys', H e.1 e.2) ∧ (edges x ys').Nodup ∧
      (∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 =
        (edges x ys').countP (fun e => decide (z ∈ e)) % 2) ∧
      lastTile x ys' = lastTile x ys := by
  by_cases hsat : ∀ v ∈ x :: ys, ∀ w, H v w → s(v, w) ∈ edges x ys
  · exact Or.inl hsat
  · right
    push_neg at hsat
    obtain ⟨v, hv, w, hvw, hnot⟩ := hsat
    have hadj1 : ∀ e ∈ pairs v [w], H e.1 e.2 := by
      intro e he
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact hvw
    have hnd1 : (edges v [w]).Nodup := by simp [edges]
    have hdisj1 : ∀ e ∈ edges v [w], e ∉ edges x ys := by
      intro e he
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact hnot
    obtain ⟨qs, h1, h2, h3, h4⟩ := walk_until_stuck hirr hlt (edges x ys) v (n.choose 2) [w]
      (by omega) hadj1 hnd1 hdisj1
    have hcl := stuck_at_start hsymm hirr hlt (trail_edge hadj) hnd hpar (by simp) h1 h2 h3 h4
    obtain ⟨ys', hlen, h5, hperm, h7⟩ := splice_open hadj hv h1 hcl
    have hnd' : (edges x ys').Nodup := by
      rw [hperm.nodup_iff, List.nodup_append]
      exact ⟨h2, hnd, fun a ha b hb hab => h3 a ha (by rw [hab]; exact hb)⟩
    refine ⟨ys', by rw [hlen, List.length_append, List.length_singleton]; omega, h5, hnd', ?_,
      h7⟩
    intro z hz
    rw [hperm.countP_eq, List.countP_append, hpar z hz]
    have hC := countP_edges_mod_two v ([w] ++ qs) (ne_of_adj hirr h1) z
    rw [hcl] at hC
    split_ifs at hC <;> omega

/-- **Euler's theorem for trails** (Hierholzer). A trail of `H` whose degree parities agree with
those of `H` extends, with the same ends, to a trail that uses every edge of `H` at each of its
vertices. -/
theorem trail_aux (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n) :
    ∀ (k x : ℕ) (ys : List ℕ), n.choose 2 ≤ ys.length + k →
      (∀ e ∈ pairs x ys, H e.1 e.2) → (edges x ys).Nodup →
      (∀ z, z < n → ((Finset.range n).filter (H z)).card % 2 =
        (edges x ys).countP (fun e => decide (z ∈ e)) % 2) →
      ∃ ys', (∀ e ∈ pairs x ys', H e.1 e.2) ∧ (edges x ys').Nodup ∧
        lastTile x ys' = lastTile x ys ∧ ∀ v ∈ x :: ys', ∀ w, H v w → s(v, w) ∈ edges x ys' := by
  intro k
  induction k with
  | zero =>
    intro x ys hk hadj hnd hpar
    rcases trail_step hsymm hirr hlt hadj hnd hpar with hsat | ⟨ys', hlen, h5, h6, -, -⟩
    · exact ⟨ys, hadj, hnd, rfl, hsat⟩
    · have := trail_length_le hirr hlt h5 h6
      omega
  | succ k ih =>
    intro x ys hk hadj hnd hpar
    rcases trail_step hsymm hirr hlt hadj hnd hpar with hsat | ⟨ys', hlen, h5, h6, h7, h8⟩
    · exact ⟨ys, hadj, hnd, rfl, hsat⟩
    · obtain ⟨ys'', r1, r2, r3, r4⟩ := ih x ys' (by omega) h5 h6 h7
      exact ⟨ys'', r1, r2, r3.trans h8, r4⟩

end EulerTrail

/-! ## The game -/

section Theorem2

variable {b : Board}

theorem Standard.symm' {x y : ℕ} (h : Standard b x y) : Standard b y x :=
  ⟨fun e => h.1 e.symm, by rw [common_comm]; exact h.2⟩

theorem ne_zero_of_standard {X Y : ℕ} (h : Standard b X Y) : tile b X ≠ 0 := fun h0 =>
  h.2 (by rw [common, h0, Nat.zero_and])

theorem shared_feature {X Y : ℕ} (h : common b X Y ≠ 0) :
    ∃ f, (tile b X).testBit f = true ∧ (tile b Y).testBit f = true := by
  obtain ⟨f, hf⟩ := exists_testBit_of_ne_zero h
  rw [common, Nat.testBit_land, Bool.and_eq_true] at hf
  exact ⟨f, hf⟩

theorem holders_pos {f X : ℕ} (hX : (tile b X).testBit f = true) : holders b f ≠ 0 := by
  have : 0 < holders b f := Finset.card_pos.mpr
    ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_length_of_testBit hX), hX⟩⟩
  omega

/-- If feature `f` is on exactly two tiles and the different tiles `X`, `Y` carry it, no other
tile does. -/
theorem only_two {f : ℕ} (h2 : holders b f = 2) {X Y Z : ℕ} (hXY : X ≠ Y)
    (hX : (tile b X).testBit f = true) (hY : (tile b Y).testBit f = true)
    (hZ : (tile b Z).testBit f = true) : Z = X ∨ Z = Y := by
  by_contra hc
  push_neg at hc
  have hsub : ({X, Y, Z} : Finset ℕ) ⊆
      (Finset.range b.length).filter (fun z => (tile b z).testBit f = true) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hz with h | h | h <;> rw [h]
    · exact ⟨lt_length_of_testBit hX, hX⟩
    · exact ⟨lt_length_of_testBit hY, hY⟩
    · exact ⟨lt_length_of_testBit hZ, hZ⟩
  have h3 : ({X, Y, Z} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hXY, hc.1.symm]), Finset.card_pair hc.2.symm]
  have := Finset.card_le_card hsub
  unfold holders at h2
  rw [h3, h2] at this
  omega

/-- A walk whose consecutive vertices are related reaches each of its vertices. -/
theorem reach_walk {R : ℕ → ℕ → Prop} : ∀ (x : ℕ) (ys : List ℕ),
    (∀ e ∈ pairs x ys, R e.1 e.2) → ∀ z ∈ x :: ys, Relation.ReflTransGen R x z
  | x, [], _, z, hz => by
    rw [List.mem_singleton] at hz
    subst hz
    exact Relation.ReflTransGen.refl
  | x, y :: ys, h, z, hz => by
    have hxy : R x y := h (x, y) (by simp [pairs])
    rcases List.mem_cons.mp hz with hz | hz
    · subst hz
      exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single hxy).trans
        (reach_walk y ys (fun e he => h e (by simp [pairs, he])) z hz)

variable (htwo : ∀ f, holders b f = 0 ∨ holders b f = 2)
include htwo

/-- In a solution, the pairs of tiles used are exactly the edges of `S`. -/
theorem Plays.mem_edges_iff_standard {x : ℕ} {ys : List ℕ} {b' : Board}
    (hp : Plays b x ys b') (hc : Cleared b') {X Y : ℕ} :
    s(X, Y) ∈ edges x ys ↔ Standard b X Y := by
  constructor
  · intro he
    obtain ⟨u, v, huv, hne, -, -⟩ := hp.edge_lt _ he
    refine ⟨?_, fun h0 => hp.not_mem_edges h0 he⟩
    rcases Sym2.eq_iff.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hne
    · rw [h1, h2]; exact fun e => hne e.symm
  · intro hs
    obtain ⟨f, hX, hY⟩ := shared_feature hs.2
    have h2 : holders b f = 2 := (htwo f).resolve_left (holders_pos hX)
    obtain ⟨st, hst, hd⟩ := hp.exists_delete hc hX
    obtain ⟨o, hoX, ho, -, hof⟩ := hp.partner hst hd
    rcases only_two h2 hs.1 hX hY hof with h | h
    · exact absurd h hoX
    · rw [← h]; exact ho

/-- In a solution, the degree of a tile in `S` is its number of used pairs. -/
theorem Plays.card_standard {x : ℕ} {ys : List ℕ} {b' : Board} (hp : Plays b x ys b')
    (hc : Cleared b') (X : ℕ) :
    ((Finset.range b.length).filter (Standard b X)).card =
      (edges x ys).countP (fun e => decide (X ∈ e)) := by
  have hlt : ∀ e ∈ edges x ys, ∀ a ∈ e, a < b.length := by
    intro e he a ha
    obtain ⟨u, v, rfl, -, hu, hv⟩ := hp.edge_lt e he
    rcases Sym2.mem_iff.mp ha with h | h <;> rw [h]
    · exact hu
    · exact hv
  rw [← card_nbrs hp.edges_nodup hlt X]
  congr 1
  ext Y
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [hp.mem_edges_iff_standard htwo hc]

/-- **Theorem 2, "only if".** -/
theorem theorem2_only_if (hsol : Solvable b) :
    (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
    ((Finset.range b.length).filter
      (fun X => ((Finset.range b.length).filter (Standard b X)).card % 2 = 1)).card ≤ 2 := by
  obtain ⟨x, ys, b', hp, hc⟩ := hsol
  have hreach := reach_walk x ys
    (fun e he => (hp.mem_edges_iff_standard htwo hc).mp (mem_edges_of_mem_pairs he))
  refine ⟨fun X Y hX hY => ?_, ?_⟩
  · have hXr := hreach X (List.mem_cons.mpr (hp.visits hc hX))
    have hYr := hreach Y (List.mem_cons.mpr (hp.visits hc hY))
    exact (rtg_symm (fun a c h => h.symm') hXr).trans hYr
  · calc _ ≤ ({x, lastTile x ys} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro X hX
          rw [Finset.mem_filter, hp.card_standard htwo hc X] at hX
          rcases hp.eq_of_odd_degree hX.2 with h | h
          · rw [h]; simp
          · rw [h]; simp
      _ ≤ 2 := Finset.card_le_two

/-- **Theorem 2, "if".** -/
theorem theorem2_if
    (hconn : ∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y)
    (hodd : ((Finset.range b.length).filter
      (fun X => ((Finset.range b.length).filter (Standard b X)).card % 2 = 1)).card ≤ 2) :
    Solvable b := by
  have hsymm : ∀ u w, Standard b u w → Standard b w u := fun u w h => h.symm'
  have hirr : ∀ u, ¬ Standard b u u := fun u h => h.1 rfl
  have hlt : ∀ u w, Standard b u w → u < b.length ∧ w < b.length := fun u w h => h.lt
  by_cases hempty : ∀ X, tile b X = 0
  · exact ⟨0, [], b, Plays.nil b 0, hempty⟩
  push_neg at hempty
  obtain ⟨X0, hX0⟩ := hempty
  -- a first trail, from a non-empty tile, with the degree parities of `S`
  obtain ⟨x, ys, hx0, hadj, hnd, hpar⟩ : ∃ x ys, tile b x ≠ 0 ∧
      (∀ e ∈ pairs x ys, Standard b e.1 e.2) ∧ (edges x ys).Nodup ∧
      ∀ z, z < b.length → ((Finset.range b.length).filter (Standard b z)).card % 2 =
        (edges x ys).countP (fun e => decide (z ∈ e)) % 2 := by
    by_cases hall : ∀ z, z < b.length → ((Finset.range b.length).filter (Standard b z)).card % 2 = 0
    · exact ⟨X0, [], hX0, by simp [pairs], by simp [edges],
        fun z hz => by rw [hall z hz]; simp [edges]⟩
    · push_neg at hall
      obtain ⟨a, ha, hodd_a⟩ := hall
      have hodd_a' : ((Finset.range b.length).filter (Standard b a)).card % 2 = 1 := by omega
      -- walk from the odd vertex `a` until stuck
      obtain ⟨qs, h1, h2, -, h4⟩ := walk_until_stuck hirr hlt [] a (b.length.choose 2) []
        (by omega) (by simp [pairs]) (by simp [edges]) (by simp)
      simp only [List.nil_append] at h1 h2 h4
      have hz_card := card_nbrs_split hsymm hlt (L₁ := []) (by simp) (trail_edge h1) (by simp)
        h2 (by simp) h4
      rw [List.countP_nil, Nat.zero_add] at hz_card
      have hP := countP_edges_mod_two a qs (ne_of_adj hirr h1) (lastTile a qs)
      rw [if_pos rfl] at hP
      by_cases hza : lastTile a qs = a
      · -- the walk would have closed up at `a`, which has odd degree
        exfalso
        rw [if_pos hza] at hP
        have : ((Finset.range b.length).filter (Standard b (lastTile a qs))).card % 2 = 0 := by
          omega
        rw [hza] at this
        omega
      rw [if_neg hza] at hP
      have hzodd : ((Finset.range b.length).filter (Standard b (lastTile a qs))).card % 2 = 1 := by
        omega
      have hqs : qs ≠ [] := fun h => hza (by rw [h]; rfl)
      have hzn : lastTile a qs < b.length := mem_lt_of_adj hlt a qs h1 _ (lastTile_mem a hqs)
      -- so the odd vertices are exactly `a` and the end of the walk
      have hO : ∀ w, w < b.length →
          ((Finset.range b.length).filter (Standard b w)).card % 2 = 1 →
            w = a ∨ w = lastTile a qs := by
        have hsub : ({a, lastTile a qs} : Finset ℕ) ⊆ (Finset.range b.length).filter
            (fun X => ((Finset.range b.length).filter (Standard b X)).card % 2 = 1) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [Finset.mem_filter, Finset.mem_range]
          rcases hw with h | h <;> rw [h]
          · exact ⟨ha, hodd_a'⟩
          · exact ⟨hzn, hzodd⟩
        have hcard : ({a, lastTile a qs} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hza)
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hodd)
        intro w hw hwo
        have hmem : w ∈ (Finset.range b.length).filter
            (fun X => ((Finset.range b.length).filter (Standard b X)).card % 2 = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw, hwo⟩
        rw [← heq] at hmem
        simpa using hmem
      refine ⟨a, qs, ?_, h1, h2, fun w hw => ?_⟩
      · obtain ⟨Y, hY⟩ := Finset.card_pos.mp
          (show 0 < ((Finset.range b.length).filter (Standard b a)).card by omega)
        exact ne_zero_of_standard (Finset.mem_filter.mp hY).2
      · have hPw := countP_edges_mod_two a qs (ne_of_adj hirr h1) w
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
            have : ((Finset.range b.length).filter (Standard b w)).card % 2 ≠ 1 := fun h => by
              rcases hO w hw h with h' | h'
              · exact hwa h'
              · exact hwz h'
            omega
  -- extend it to a trail through every edge of `S` (Euler)
  obtain ⟨ys', hadj', hnd', -, hsat⟩ :=
    trail_aux hsymm hirr hlt (b.length.choose 2) x ys (by omega) hadj hnd hpar
  have hspan : ∀ Y, tile b Y ≠ 0 → Y ∈ x :: ys' := by
    intro Y hY
    have key : ∀ w, Relation.ReflTransGen (Standard b) x w → w ∈ x :: ys' := by
      intro w hw
      induction hw with
      | refl => exact List.mem_cons_self
      | tail _ hbc ih => exact mem_of_mem_edges (hsat _ ih _ hbc) _ (Sym2.mem_mk_right _ _)
    exact key Y (hconn x Y hx0 hY)
  have hall : ∀ X Y, Standard b X Y → s(X, Y) ∈ edges x ys' := fun X Y h =>
    hsat X (hspan X (ne_zero_of_standard h)) Y h
  -- walking the trail is a teleport-free play
  have hstd : ∀ l₂ l₁, l₁ ++ l₂ = ys' → AllStd (run b x l₁) (lastTile x l₁) l₂ := by
    intro l₂
    induction l₂ with
    | nil => intro _ _; trivial
    | cons v l₂ ih =>
      intro l₁ hl
      have huv : (lastTile x l₁, v) ∈ pairs x ys' := by
        rw [← hl, pairs_append]; simp [pairs]
      have hS : Standard b (lastTile x l₁) v := hadj' _ huv
      have hnotin : s(lastTile x l₁, v) ∉ edges x l₁ := by
        have hnd2 := hnd'
        rw [← hl, edges_append, List.nodup_append] at hnd2
        intro hm
        exact hnd2.2.2 _ hm _ (by simp [edges]) rfl
      refine ⟨⟨hS.1, fun h0 => ?_⟩, ?_⟩
      · obtain ⟨f, hfu, hfv⟩ := shared_feature hS.2
        have h2 : holders b f = 2 := (htwo f).resolve_left (holders_pos hfu)
        have hframe : evolve (fun w => (tile b w).testBit f) (pairs x l₁) =
            fun w => (tile b w).testBit f := by
          apply evolve_frame
          rintro e he ⟨he1, he2⟩
          have he' : e ∈ pairs x ys' := by
            rw [← hl, pairs_append, List.mem_append]; exact Or.inl he
          have hne : e.1 ≠ e.2 := (hadj' e he').1
          have hmem := mem_edges_of_mem_pairs he
          rcases only_two h2 hS.1 hfu hfv he1 with h1 | h1 <;>
            rcases only_two h2 hS.1 hfu hfv he2 with h2' | h2'
          · exact hne (h1.trans h2'.symm)
          · exact hnotin (by rw [← h1, ← h2']; exact hmem)
          · exact hnotin (by rw [← h1, ← h2', Sym2.eq_swap]; exact hmem)
          · exact hne (h1.trans h2'.symm)
        have hcf : (common (run b x l₁) (lastTile x l₁) v).testBit f = true := by
          rw [common, Nat.testBit_land, testBit_run, testBit_run, hframe]
          simp only [hfu, hfv, Bool.and_self]
        rw [h0, Nat.zero_testBit] at hcf
        exact Bool.false_ne_true hcf
      · have := ih (l₁ ++ [v]) (by rw [← hl]; simp)
        rw [run_append, lastTile_append] at this
        exact this
  -- and it empties the board: each feature's two tiles are joined by a move of the trail
  have hclear : Cleared (run b x ys') := by
    intro t
    apply Nat.eq_of_testBit_eq
    intro f
    rw [Nat.zero_testBit, testBit_run]
    rcases htwo f with h0 | h2
    · have hnone : (fun w => (tile b w).testBit f) = fun _ => false := by
        funext w
        by_contra hw
        rw [Bool.not_eq_false] at hw
        exact holders_pos hw h0
      rw [hnone]
      exact evolve_false _ t
    · obtain ⟨p, hpmem⟩ := Finset.card_pos.mp (show 0 < holders b f by omega)
      obtain ⟨q, hqmem, hqp⟩ := Finset.exists_mem_ne (show 1 < holders b f by omega) p
      have hp := (Finset.mem_filter.mp hpmem).2
      have hq := (Finset.mem_filter.mp hqmem).2
      have hS : Standard b p q := by
        refine ⟨hqp.symm, fun h0 => ?_⟩
        have hcf : (common b p q).testBit f = true := by
          rw [common, Nat.testBit_land, hp, hq]; rfl
        rw [h0, Nat.zero_testBit] at hcf
        exact Bool.false_ne_true hcf
      have hmem := hall p q hS
      rw [edges_eq_map_pairs, List.mem_map] at hmem
      obtain ⟨e, he, hee⟩ := hmem
      exact evolve_pair _ _
        (fun w => ⟨fun hw => only_two h2 hqp.symm hp hq hw,
          by rintro (h | h) <;> rw [h] <;> assumption⟩)
        hqp.symm (fun e he => (hadj' e he).1) ⟨e, he, hee⟩ t
  exact ⟨x, ys', run b x ys', plays_run b x ys' (hstd ys' [] rfl), hclear⟩

/-- **Theorem 2.** If every feature is on exactly two tiles (or none), the board is solvable
without teleports if and only if the graph `S` (two different tiles adjacent when they share a
feature) is connected on the non-empty tiles and has at most two vertices of odd degree. -/
theorem theorem2 :
    Solvable b ↔
      (∀ X Y, tile b X ≠ 0 → tile b Y ≠ 0 → Relation.ReflTransGen (Standard b) X Y) ∧
      ((Finset.range b.length).filter
        (fun X => ((Finset.range b.length).filter (Standard b X)).card % 2 = 1)).card ≤ 2 :=
  ⟨theorem2_only_if htwo, fun ⟨h1, h2⟩ => theorem2_if htwo h1 h2⟩

end Theorem2

end TilesProof
