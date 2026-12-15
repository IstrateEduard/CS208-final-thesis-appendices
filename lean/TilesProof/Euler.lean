import TilesProof.NP

/-!
# Euler's theorem, and Theorem 3 as an equivalence for every graph

`onlyIf` turns a solution of `I(G)` into a connected spanning subgraph `H` of `G` in which
every degree is even. Euler's theorem turns `H` into a closed trail through every vertex, which
is what `solvable_of_trail` needs. So, for every simple graph `G` with at least two vertices,
`I(G)` is solvable without teleports if and only if `G` has a spanning closed trail
(`solvable_iff_spanningClosedTrail`), as Theorem 3 of `research/tiles/tiles_np_complete.md`
states.

The proof of Euler's theorem is Hierholzer's. Start with the empty closed trail at vertex 0.
While some vertex of the closed trail `T` has an edge that `T` does not use, walk from that
vertex along unused edges until stuck. Every degree is even, so the walk can only get stuck
where it started (`stuck_closed`, a parity count): it is a closed trail, and it is spliced
into `T` (`splice`). This stops, since `T` grows and has at most `n(n-1)/2` edges. When it stops,
every edge at a vertex of `T` is in `T`, so by connectedness `T` passes every vertex.
-/

namespace TilesProof

open Classical

/-! ## Walks -/

theorem edges_eq_map_pairs : ∀ (x : ℕ) (l : List ℕ),
    edges x l = (pairs x l).map (fun p => s(p.1, p.2))
  | _, [] => rfl
  | x, y :: l => by rw [edges, pairs, List.map_cons, edges_eq_map_pairs y l]

theorem exists_eq_append_lastTile : ∀ (x : ℕ) (l : List ℕ), l ≠ [] →
    ∃ r, l = r ++ [lastTile x l]
  | _, [], h => absurd rfl h
  | _, [_], _ => ⟨[], rfl⟩
  | _, y :: z :: l, _ => by
    obtain ⟨r, hr⟩ := exists_eq_append_lastTile y (z :: l) (List.cons_ne_nil z l)
    exact ⟨y :: r, by rw [lastTile_cons, List.cons_append, ← hr]⟩

/-- In a walk, every vertex meets an even number of edges, except the two ends when they
differ. -/
theorem countP_edges_mod_two : ∀ (x : ℕ) (ys : List ℕ), (∀ e ∈ pairs x ys, e.1 ≠ e.2) → ∀ v,
    (edges x ys).countP (fun e => decide (v ∈ e)) % 2 =
      ((if v = x then 1 else 0) + (if v = lastTile x ys then 1 else 0)) % 2
  | x, [], _, v => by
    simp only [edges, List.countP_nil, lastTile]
    by_cases h : v = x <;> simp [h]
  | x, y :: ys, hne, v => by
    have hxy : x ≠ y := hne (x, y) (by simp [pairs])
    have ih := countP_edges_mod_two y ys (fun e he => hne e (by simp [pairs, he])) v
    rw [edges, List.countP_cons, lastTile_cons]
    generalize (edges y ys).countP (fun e => decide (v ∈ e)) = D at ih ⊢
    generalize lastTile y ys = L at ih ⊢
    simp only [Sym2.mem_iff, decide_eq_true_eq]
    split_ifs at ih ⊢ <;> omega

section Euler

variable {n : ℕ} {H : ℕ → ℕ → Prop}

theorem ne_of_adj (hirr : ∀ u, ¬ H u u) {x : ℕ} {l : List ℕ}
    (hadj : ∀ e ∈ pairs x l, H e.1 e.2) : ∀ e ∈ pairs x l, e.1 ≠ e.2 :=
  fun e he h => hirr e.2 (by have h' := hadj e he; rwa [h] at h')

theorem trail_edge {x : ℕ} {l : List ℕ} (hadj : ∀ e ∈ pairs x l, H e.1 e.2) :
    ∀ e ∈ edges x l, ∃ a b, e = s(a, b) ∧ H a b := by
  intro e he
  rw [edges_eq_map_pairs, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact ⟨p.1, p.2, rfl, hadj p hp⟩

theorem mem_lt_of_adj (hlt : ∀ u w, H u w → u < n ∧ w < n) :
    ∀ (u : ℕ) (ps : List ℕ), (∀ e ∈ pairs u ps, H e.1 e.2) → ∀ y ∈ ps, y < n
  | _, [], _, y, hy => by simp at hy
  | u, p :: ps, h, y, hy => by
    rw [List.mem_cons] at hy
    rcases hy with hy | hy
    · rw [hy]; exact (hlt _ _ (h (u, p) (by simp [pairs]))).2
    · exact mem_lt_of_adj hlt p ps (fun e he => h e (by simp [pairs, he])) y hy

/-- A trail of `H` has at most `n(n-1)/2` edges. -/
theorem trail_length_le (hirr : ∀ u, ¬ H u u) (hlt : ∀ u w, H u w → u < n ∧ w < n)
    {x : ℕ} {l : List ℕ} (hadj : ∀ e ∈ pairs x l, H e.1 e.2) (hnd : (edges x l).Nodup) :
    l.length ≤ n.choose 2 := by
  rw [← length_edges x l]
  refine length_le_choose hnd (fun e he => ?_)
  rw [edges_eq_map_pairs, List.mem_map] at he
  obtain ⟨p, hp, rfl⟩ := he
  have h := hadj p hp
  exact ⟨p.1, p.2, rfl, ne_of_adj hirr hadj p hp, (hlt _ _ h).1, (hlt _ _ h).2⟩

/-! ## Counting the edges at a vertex -/

/-- The edges of a list at `z`, counted by their other ends. -/
theorem card_nbrs {L : List (Sym2 ℕ)} (hnd : L.Nodup) (hlt : ∀ e ∈ L, ∀ a ∈ e, a < n)
    (z : ℕ) : ((Finset.range n).filter (fun w => s(z, w) ∈ L)).card =
      L.countP (fun e => decide (z ∈ e)) := by
  have hinj : Function.Injective (fun w : ℕ => s(z, w)) := fun a b h => Sym2.congr_right.mp h
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨-, he⟩, rfl⟩
    exact ⟨he, Sym2.mem_mk_left z w⟩
  · rintro ⟨he, hz⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hz
    exact ⟨w, ⟨hlt _ he w (Sym2.mem_mk_right z w), he⟩, rfl⟩

/-- If every edge of `H` at `z` is in `L₁` or in `L₂` (two disjoint lists of edges of `H`,
neither with repeats), the degree of `z` is the number of edges of `L₁` at `z` plus the number
of edges of `L₂` at `z`. -/
theorem card_nbrs_split (hsymm : ∀ u w, H u w → H w u) (hlt : ∀ u w, H u w → u < n ∧ w < n)
    {L₁ L₂ : List (Sym2 ℕ)} (h₁ : ∀ e ∈ L₁, ∃ a b, e = s(a, b) ∧ H a b)
    (h₂ : ∀ e ∈ L₂, ∃ a b, e = s(a, b) ∧ H a b) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hdisj : ∀ e ∈ L₂, e ∉ L₁) {z : ℕ} (hst : ∀ w, H z w → s(z, w) ∈ L₁ ∨ s(z, w) ∈ L₂) :
    ((Finset.range n).filter (H z)).card =
      L₁.countP (fun e => decide (z ∈ e)) + L₂.countP (fun e => decide (z ∈ e)) := by
  have hH : ∀ L : List (Sym2 ℕ), (∀ e ∈ L, ∃ a b, e = s(a, b) ∧ H a b) →
      ∀ w, s(z, w) ∈ L → H z w := by
    intro L hL w hw
    obtain ⟨a, b, he, hab⟩ := hL _ hw
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hab
    · rw [h1, h2]; exact hsymm _ _ hab
  have hlt' : ∀ L : List (Sym2 ℕ), (∀ e ∈ L, ∃ a b, e = s(a, b) ∧ H a b) →
      ∀ e ∈ L, ∀ c ∈ e, c < n := by
    intro L hL e he c hc
    obtain ⟨a, b, rfl, hab⟩ := hL e he
    rcases Sym2.mem_iff.mp hc with h | h
    · rw [h]; exact (hlt _ _ hab).1
    · rw [h]; exact (hlt _ _ hab).2
  rw [← card_nbrs hnd₁ (hlt' L₁ h₁) z, ← card_nbrs hnd₂ (hlt' L₂ h₂) z,
    ← Finset.card_filter_add_card_filter_not (s := (Finset.range n).filter (H z))
      (fun w => s(z, w) ∈ L₁), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext w
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hw, -, h⟩; exact ⟨hw, h⟩
    · rintro ⟨hw, h⟩; exact ⟨hw, hH L₁ h₁ w h, h⟩
  · ext w
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hw, hzw, h⟩
      exact ⟨hw, (hst w hzw).resolve_left h⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, hH L₂ h₂ w h, fun h' => hdisj _ h h'⟩

/-! ## Walking along unused edges -/

/-- Either the walk is stuck (every edge at its end is used, by `ET` or by the walk), or it
can be extended by an unused edge. -/
theorem walk_extend (ET : List (Sym2 ℕ)) (u : ℕ) {ps : List ℕ}
    (hadj : ∀ e ∈ pairs u ps, H e.1 e.2) (hnd : (edges u ps).Nodup)
    (hdisj : ∀ e ∈ edges u ps, e ∉ ET) :
    (∀ w, H (lastTile u ps) w → s(lastTile u ps, w) ∈ ET ∨ s(lastTile u ps, w) ∈ edges u ps) ∨
    ∃ w, (∀ e ∈ pairs u (ps ++ [w]), H e.1 e.2) ∧ (edges u (ps ++ [w])).Nodup ∧
      (∀ e ∈ edges u (ps ++ [w]), e ∉ ET) := by
  by_cases hst : ∀ w, H (lastTile u ps) w →
      s(lastTile u ps, w) ∈ ET ∨ s(lastTile u ps, w) ∈ edges u ps
  · exact Or.inl hst
  · right
    push_neg at hst
    obtain ⟨w, hw, hwT, hwP⟩ := hst
    have hpairs : pairs u (ps ++ [w]) = pairs u ps ++ [(lastTile u ps, w)] := by
      rw [pairs_append]; rfl
    have hedges : edges u (ps ++ [w]) = edges u ps ++ [s(lastTile u ps, w)] := by
      rw [edges_append]; rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · intro e he
      rw [hpairs, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hadj e he
      · rw [he]; exact hw
    · rw [hedges, List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      rw [hab, hb] at ha
      exact hwP ha
    · intro e he
      rw [hedges, List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact hdisj e he
      · rw [he]; exact hwT

/-- Walk on along unused edges until stuck. -/
theorem walk_until_stuck (hirr : ∀ u, ¬ H u u) (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (ET : List (Sym2 ℕ)) (u : ℕ) :
    ∀ (k : ℕ) (ps : List ℕ), n.choose 2 ≤ ps.length + k →
      (∀ e ∈ pairs u ps, H e.1 e.2) → (edges u ps).Nodup → (∀ e ∈ edges u ps, e ∉ ET) →
      ∃ qs, (∀ e ∈ pairs u (ps ++ qs), H e.1 e.2) ∧ (edges u (ps ++ qs)).Nodup ∧
        (∀ e ∈ edges u (ps ++ qs), e ∉ ET) ∧
        ∀ w, H (lastTile u (ps ++ qs)) w →
          s(lastTile u (ps ++ qs), w) ∈ ET ∨ s(lastTile u (ps ++ qs), w) ∈ edges u (ps ++ qs) := by
  intro k
  induction k with
  | zero =>
    intro ps hk hadj hnd hdisj
    rcases walk_extend ET u hadj hnd hdisj with hst | ⟨w, hadj', hnd', -⟩
    · refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hadj, hnd, hdisj, hst⟩
    · have := trail_length_le hirr hlt hadj' hnd'
      rw [List.length_append, List.length_singleton] at this
      omega
  | succ k ih =>
    intro ps hk hadj hnd hdisj
    rcases walk_extend ET u hadj hnd hdisj with hst | ⟨w, hadj', hnd', hdisj'⟩
    · refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hadj, hnd, hdisj, hst⟩
    · obtain ⟨qs, h1, h2, h3, h4⟩ := ih (ps ++ [w])
        (by rw [List.length_append, List.length_singleton]; omega) hadj' hnd' hdisj'
      refine ⟨w :: qs, ?_⟩
      rw [show ps ++ w :: qs = ps ++ [w] ++ qs by simp]
      exact ⟨h1, h2, h3, h4⟩

/-- **Parity.** When every degree is even, a nonempty walk along edges that a closed trail
does not use can only get stuck at its start. -/
theorem stuck_closed (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (heven : ∀ v, v < n → Even ((Finset.range n).filter (H v)).card)
    {x : ℕ} {ys : List ℕ} (hTadj : ∀ e ∈ pairs x ys, H e.1 e.2) (hTnd : (edges x ys).Nodup)
    (hTc : lastTile x ys = x) {u : ℕ} {ps : List ℕ} (hne : ps ≠ [])
    (hadj : ∀ e ∈ pairs u ps, H e.1 e.2) (hnd : (edges u ps).Nodup)
    (hdisj : ∀ e ∈ edges u ps, e ∉ edges x ys)
    (hst : ∀ w, H (lastTile u ps) w →
      s(lastTile u ps, w) ∈ edges x ys ∨ s(lastTile u ps, w) ∈ edges u ps) :
    lastTile u ps = u := by
  by_contra hzu
  have hzn : lastTile u ps < n := mem_lt_of_adj hlt u ps hadj _ (lastTile_mem u hne)
  have hsplit := card_nbrs_split hsymm hlt (trail_edge hTadj) (trail_edge hadj) hTnd hnd
    hdisj hst
  have hT := countP_edges_mod_two x ys (ne_of_adj hirr hTadj) (lastTile u ps)
  have hP := countP_edges_mod_two u ps (ne_of_adj hirr hadj) (lastTile u ps)
  rw [hTc] at hT
  rw [if_neg hzu, if_pos rfl] at hP
  have he := Nat.even_iff.mp (heven _ hzn)
  rw [hsplit] at he
  split_ifs at hT <;> omega

/-! ## Splicing a closed walk into a closed trail -/

theorem splice {x : ℕ} {ys : List ℕ} (hTadj : ∀ e ∈ pairs x ys, H e.1 e.2)
    (hTnd : (edges x ys).Nodup) (hTc : lastTile x ys = x) {u : ℕ} (hu : u ∈ x :: ys)
    {cs : List ℕ} (hadj : ∀ e ∈ pairs u cs, H e.1 e.2) (hnd : (edges u cs).Nodup)
    (hdisj : ∀ e ∈ edges u cs, e ∉ edges x ys) (hc : lastTile u cs = u) :
    ∃ ys', ys'.length = ys.length + cs.length ∧ (∀ e ∈ pairs x ys', H e.1 e.2) ∧
      (edges x ys').Nodup ∧ lastTile x ys' = x := by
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
  · rw [edges_append, hl₁, edges_append, hc]
    rw [edges_append, hl₁] at hTnd hdisj
    have hperm : (edges x l₁ ++ (edges u cs ++ edges u l₂)).Perm
        (edges u cs ++ (edges x l₁ ++ edges u l₂)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hnd, hTnd, fun a ha b hb hab => hdisj a ha (by rw [hab]; exact hb)⟩
  · rw [lastTile_append, hl₁, lastTile_append, hc, ← hl₁, ← lastTile_append]
    exact hTc

/-! ## Hierholzer's procedure -/

/-- One round: the closed trail uses every edge at each of its vertices, or it can be made
longer. -/
theorem euler_step (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (heven : ∀ v, v < n → Even ((Finset.range n).filter (H v)).card)
    {x : ℕ} {ys : List ℕ} (hadj : ∀ e ∈ pairs x ys, H e.1 e.2) (hnd : (edges x ys).Nodup)
    (hc : lastTile x ys = x) :
    (∀ v ∈ x :: ys, ∀ w, H v w → s(v, w) ∈ edges x ys) ∨
    ∃ ys', ys.length < ys'.length ∧ (∀ e ∈ pairs x ys', H e.1 e.2) ∧ (edges x ys').Nodup ∧
      lastTile x ys' = x := by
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
    have hcl := stuck_closed hsymm hirr hlt heven hadj hnd hc (by simp) h1 h2 h3 h4
    obtain ⟨ys', hlen, h5, h6, h7⟩ := splice hadj hnd hc hv h1 h2 h3 hcl
    exact ⟨ys', by rw [hlen, List.length_append, List.length_singleton]; omega, h5, h6, h7⟩

theorem euler_aux (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (heven : ∀ v, v < n → Even ((Finset.range n).filter (H v)).card) :
    ∀ (k x : ℕ) (ys : List ℕ), n.choose 2 ≤ ys.length + k →
      (∀ e ∈ pairs x ys, H e.1 e.2) → (edges x ys).Nodup → lastTile x ys = x →
      ∃ ys', (∀ e ∈ pairs x ys', H e.1 e.2) ∧ (edges x ys').Nodup ∧ lastTile x ys' = x ∧
        ∀ v ∈ x :: ys', ∀ w, H v w → s(v, w) ∈ edges x ys' := by
  intro k
  induction k with
  | zero =>
    intro x ys hk hadj hnd hc
    rcases euler_step hsymm hirr hlt heven hadj hnd hc with hsat | ⟨ys', hlen, h5, h6, -⟩
    · exact ⟨ys, hadj, hnd, hc, hsat⟩
    · have := trail_length_le hirr hlt h5 h6
      omega
  | succ k ih =>
    intro x ys hk hadj hnd hc
    rcases euler_step hsymm hirr hlt heven hadj hnd hc with hsat | ⟨ys', hlen, h5, h6, h7⟩
    · exact ⟨ys, hadj, hnd, hc, hsat⟩
    · exact ih x ys' (by omega) h5 h6 h7

/-- **Euler's theorem** (the part used here). If `H` is a connected graph on the vertices
`0, …, n - 1` in which every vertex has even degree, then `H` has a closed trail, starting
and ending at vertex 0, that passes every vertex. -/
theorem euler (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (heven : ∀ v, v < n → Even ((Finset.range n).filter (H v)).card)
    (hconn : ∀ u w, u < n → w < n → Relation.ReflTransGen H u w) (hn : 0 < n) :
    ∃ ys, (∀ e ∈ pairs 0 ys, H e.1 e.2) ∧ (edges 0 ys).Nodup ∧ lastTile 0 ys = 0 ∧
      ∀ u, u < n → u ∈ (0 : ℕ) :: ys := by
  obtain ⟨ys, hadj, hnd, hc, hsat⟩ := euler_aux hsymm hirr hlt heven (n.choose 2) 0 []
    (by simp) (by simp [pairs]) (by simp [edges]) rfl
  refine ⟨ys, hadj, hnd, hc, fun u hu => ?_⟩
  have key : ∀ w, Relation.ReflTransGen H 0 w → w ∈ (0 : ℕ) :: ys := by
    intro w hw
    induction hw with
    | refl => exact List.mem_cons_self
    | tail _ hbc ih => exact mem_of_mem_edges (hsat _ ih _ hbc) _ (Sym2.mem_mk_right _ _)
  exact key u (hconn 0 u hn hu)

end Euler

/-! ## Theorem 3 -/

/-- **Theorem 3, as an equivalence.** For a simple graph `G` with at least two vertices,
`I(G)` can be cleared without teleports if and only if `G` has a spanning closed trail. -/
theorem solvable_iff_spanningClosedTrail (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n) :
    Solvable (boardI G) ↔ ∃ v₁ rest, SpanningClosedTrail G v₁ rest := by
  constructor
  · intro hsol
    obtain ⟨H, hsub, hsymm, hconn, hdeg⟩ := onlyIf G hG hn hsol
    have hirr : ∀ u, ¬ H u u := fun u h => by
      have := hsub u u h; rw [hG.irrefl] at this; exact Bool.false_ne_true this
    have hlt : ∀ u w, H u w → u < G.n ∧ w < G.n := fun u w h => hG.lt u w (hsub u w h)
    obtain ⟨ys, hadj, hnd, hc, hspan⟩ :=
      euler hsymm hirr hlt (fun v hv => (hdeg v hv).1) hconn (by omega)
    have hne : ys ≠ [] := by
      rintro rfl
      have h1 := hspan 1 (by omega)
      simp at h1
    obtain ⟨rest, hrest⟩ := exists_eq_append_lastTile 0 ys hne
    rw [hc] at hrest
    subst hrest
    refine ⟨0, rest, fun e he => hsub _ _ (hadj e he), hnd, fun u hu => ?_⟩
    have := hspan u hu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at this ⊢
    tauto
  · rintro ⟨v₁, rest, h1, h2, h3⟩
    exact solvable_of_trail G hG v₁ rest h1 h2 h3

/-- **Theorem 3**, both statements, as equivalences: for every simple graph `G` with at least
two vertices, `I(G)` is solvable without teleports iff `G` has a spanning closed trail; and if
`G` has maximum degree at most 3, iff `G` has a Hamiltonian cycle. -/
theorem theorem3_iff (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n) :
    (Solvable (boardI G) ↔ ∃ v₁ rest, SpanningClosedTrail G v₁ rest) ∧
    ((∀ v, v < G.n → ((Finset.range G.n).filter (fun w => G.adj v w = true)).card ≤ 3) →
      (Solvable (boardI G) ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest)) :=
  ⟨solvable_iff_spanningClosedTrail G hG hn, solvable_iff_hamiltonian G hG hn⟩

end TilesProof
