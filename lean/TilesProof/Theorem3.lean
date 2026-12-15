import TilesProof.If

/-!
# Theorem 3, both directions

`research/tiles/tiles_np_complete.md`, Theorem 3: `I(G)` can be cleared without teleports
exactly when `G` has a closed trail through every vertex; for graphs of maximum degree 3,
exactly when `G` has a Hamiltonian cycle. This file puts the two directions proved in
`If.lean` and `OnlyIf.lean` side by side.
-/

namespace TilesProof

open Classical

/-! ## A Hamiltonian cycle is a closed trail -/

theorem mem_of_mem_edges : ∀ {x : ℕ} {l : List ℕ} {e : Sym2 ℕ}, e ∈ edges x l →
    ∀ z ∈ e, z ∈ x :: l
  | _, [], _, h, _, _ => by simp [edges] at h
  | x, y :: l, e, h, z, hz => by
    rw [edges, List.mem_cons] at h
    rcases h with rfl | h
    · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_edges h z hz)

/-- A path that visits no vertex twice uses no edge twice. -/
theorem edges_nodup_of_nodup : ∀ {x : ℕ} {l : List ℕ}, (x :: l).Nodup → (edges x l).Nodup
  | _, [], _ => by simp [edges]
  | x, y :: l, h => by
    rw [edges, List.nodup_cons]
    have h' := List.nodup_cons.mp h
    exact ⟨fun hm => h'.1 (mem_of_mem_edges hm x (Sym2.mem_mk_left x y)),
      edges_nodup_of_nodup h'.2⟩

theorem edges_append : ∀ (x : ℕ) (l₁ l₂ : List ℕ),
    edges x (l₁ ++ l₂) = edges x l₁ ++ edges (lastTile x l₁) l₂
  | _, [], _ => rfl
  | x, y :: l₁, l₂ => by simp only [List.cons_append, edges, lastTile, edges_append y l₁ l₂]

theorem lastTile_mem : ∀ (x : ℕ) {l : List ℕ}, l ≠ [] → lastTile x l ∈ l
  | _, [], h => absurd rfl h
  | _, [y], _ => by simp [lastTile]
  | _, y :: z :: l, _ => List.mem_cons_of_mem _ (lastTile_mem y (List.cons_ne_nil z l))

/-- A Hamiltonian cycle (at least three vertices, none repeated) uses no edge twice. -/
theorem edges_nodup_of_cycle {v₁ : ℕ} {rest : List ℕ} (hnd : (v₁ :: rest).Nodup)
    (h3 : 2 ≤ rest.length) : (edges v₁ (rest ++ [v₁])).Nodup := by
  rw [edges_append]
  show (edges v₁ rest ++ [s(lastTile v₁ rest, v₁)]).Nodup
  obtain ⟨hv₁, hrest⟩ := List.nodup_cons.mp hnd
  have key : s(lastTile v₁ rest, v₁) ∉ edges v₁ rest := by
    cases rest with
    | nil => simp at h3
    | cons r rest' =>
      have hr := List.nodup_cons.mp hrest
      have hne : rest' ≠ [] := by rintro rfl; simp at h3
      intro hm
      rw [edges, List.mem_cons] at hm
      rcases hm with h | h
      · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hv₁ (h1 ▸ lastTile_mem v₁ (List.cons_ne_nil r rest'))
        · have : lastTile r rest' ∈ rest' := lastTile_mem r hne
          exact hr.1 (h1 ▸ this)
      · exact hv₁ (mem_of_mem_edges h v₁ (Sym2.mem_mk_right _ _))
  have : (s(lastTile v₁ rest, v₁) :: edges v₁ rest).Nodup :=
    List.nodup_cons.mpr ⟨key, edges_nodup_of_nodup hnd⟩
  exact List.nodup_append_comm.mp this

/-! ## The statements -/

/-- `v₁, rest…, v₁` is a closed trail of `G` that passes through every vertex and uses no
edge twice. -/
def SpanningClosedTrail (G : Graph) (v₁ : ℕ) (rest : List ℕ) : Prop :=
  (∀ e ∈ pairs v₁ (rest ++ [v₁]), G.adj e.1 e.2 = true) ∧ (edges v₁ (rest ++ [v₁])).Nodup ∧
    ∀ u, u < G.n → u ∈ v₁ :: rest

/-- `v₁, rest…, v₁` is a Hamiltonian cycle of `G`: every vertex exactly once, at least three
vertices, consecutive vertices (and the last and the first) adjacent. -/
def HamiltonianCycle (G : Graph) (v₁ : ℕ) (rest : List ℕ) : Prop :=
  (v₁ :: rest).Nodup ∧ 2 ≤ rest.length ∧
    (∀ e ∈ pairs v₁ (rest ++ [v₁]), G.adj e.1 e.2 = true) ∧ ∀ u, u < G.n → u ∈ v₁ :: rest

theorem HamiltonianCycle.trail {G : Graph} {v₁ : ℕ} {rest : List ℕ}
    (h : HamiltonianCycle G v₁ rest) : SpanningClosedTrail G v₁ rest :=
  ⟨h.2.2.1, edges_nodup_of_cycle h.1 h.2.1, h.2.2.2⟩

/-- **Theorem 3** for every simple graph `G` with at least two vertices.

* If `G` has a closed trail through every vertex that uses no edge twice, then `I(G)` can be
  cleared without teleports (by the play of Section 6.2).
* If `I(G)` can be cleared without teleports, then `G` has a connected spanning subgraph `H` in
  which every vertex has even degree, at least 2. -/
theorem theorem3 (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n) :
    ((∃ v₁ rest, SpanningClosedTrail G v₁ rest) → Solvable (boardI G)) ∧
    (Solvable (boardI G) → ∃ H : ℕ → ℕ → Prop,
      (∀ u w, H u w → G.adj u w = true) ∧
      (∀ u w, H u w → H w u) ∧
      (∀ u w, u < G.n → w < G.n → Relation.ReflTransGen H u w) ∧
      (∀ v, v < G.n → Even ((Finset.range G.n).filter (H v)).card ∧
                      2 ≤ ((Finset.range G.n).filter (H v)).card)) :=
  ⟨fun ⟨v₁, rest, h1, h2, h3⟩ => solvable_of_trail G hG v₁ rest h1 h2 h3, onlyIf G hG hn⟩

/-- **Theorem 3 for graphs of maximum degree 3** (the case used for NP-hardness).

* If `G` has a Hamiltonian cycle, then `I(G)` can be cleared without teleports.
* If `I(G)` can be cleared without teleports, then `G` has a connected spanning subgraph in which
  every vertex has degree exactly 2, that is, a Hamiltonian cycle. -/
theorem theorem3_maxDegree3 (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → ((Finset.range G.n).filter (fun w => G.adj v w = true)).card ≤ 3) :
    ((∃ v₁ rest, HamiltonianCycle G v₁ rest) → Solvable (boardI G)) ∧
    (Solvable (boardI G) → ∃ H : ℕ → ℕ → Prop,
      (∀ u w, H u w → G.adj u w = true) ∧
      (∀ u w, H u w → H w u) ∧
      (∀ u w, u < G.n → w < G.n → Relation.ReflTransGen H u w) ∧
      (∀ v, v < G.n → ((Finset.range G.n).filter (H v)).card = 2)) :=
  ⟨fun ⟨v₁, rest, h⟩ => (theorem3 G hG hn).1 ⟨v₁, rest, h.trail⟩,
   onlyIf_maxDegree3 G hG hn hdeg⟩

/-! ## A connected spanning subgraph with all degrees 2 is a Hamiltonian cycle

We walk around it: from the current end of the path, step to the neighbour we did not come
from. Either that neighbour is new (the path grows), or it is the start (the path closes into a
cycle). It cannot be any other vertex of the path, whose two neighbours are already its two
neighbours on the path. The cycle has both neighbours of each of its vertices, so by
connectedness it contains every vertex. -/

section TwoRegular

variable {n : ℕ} {H : ℕ → ℕ → Prop}

theorem length_le_of_nodup {l : List ℕ} (hnd : l.Nodup) (h : ∀ z ∈ l, z < n) : l.length ≤ n := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range n).card :=
        Finset.card_le_card (fun z hz => by
          rw [List.mem_toFinset] at hz; rw [Finset.mem_range]; exact h z hz)
    _ = n := Finset.card_range n

/-- A vertex with exactly two neighbours `a ≠ b` has no other neighbour. -/
theorem two_nbrs (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (hdeg : ∀ v, v < n → ((Finset.range n).filter (H v)).card = 2) {v a b : ℕ} (hv : v < n)
    (ha : H v a) (hb : H v b) (hab : a ≠ b) : ∀ y, H v y → y = a ∨ y = b := by
  intro y hy
  by_contra hc
  push_neg at hc
  have hsub : ({a, b, y} : Finset ℕ) ⊆ (Finset.range n).filter (H v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hz with rfl | rfl | rfl
    · exact ⟨(hlt _ _ ha).2, ha⟩
    · exact ⟨(hlt _ _ hb).2, hb⟩
    · exact ⟨(hlt _ _ hy).2, hy⟩
  have h3 : ({a, b, y} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hc.1.symm]), Finset.card_pair hc.2.symm]
  have := Finset.card_le_card hsub
  rw [h3, hdeg v hv] at this
  omega

/-- The path `v₁ :: rest` ending at `c = lastTile v₁ rest`, which it reached from `p`, is a
path of `H` with the properties of the walk described above. -/
structure WalkState (n : ℕ) (H : ℕ → ℕ → Prop) (v₁ p : ℕ) (rest : List ℕ) : Prop where
  ne : rest ≠ []
  nodup : (v₁ :: rest).Nodup
  lt : ∀ z ∈ v₁ :: rest, z < n
  path : ∀ e ∈ pairs v₁ rest, H e.1 e.2
  prev : H p (lastTile v₁ rest)
  prev_mem : p ∈ v₁ :: rest
  prev_one : rest.length = 1 → p = v₁
  inner : ∀ z ∈ v₁ :: rest, z ≠ v₁ → z ≠ lastTile v₁ rest →
    (∀ y, H z y → y ∈ v₁ :: rest) ∧ (H z (lastTile v₁ rest) → z = p)

/-- `v₁ :: rest` is a Hamiltonian cycle of `H` on the vertices `0, …, n - 1`. -/
def HamH (n : ℕ) (H : ℕ → ℕ → Prop) (v₁ : ℕ) (rest : List ℕ) : Prop :=
  (v₁ :: rest).Nodup ∧ 2 ≤ rest.length ∧ (∀ e ∈ pairs v₁ (rest ++ [v₁]), H e.1 e.2) ∧
    ∀ u, u < n → u ∈ v₁ :: rest

/-- One step of the walk: it closes into a Hamiltonian cycle, or it grows by a new vertex. -/
theorem walk_step (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (hdeg : ∀ v, v < n → ((Finset.range n).filter (H v)).card = 2)
    (hconn : ∀ u w, u < n → w < n → Relation.ReflTransGen H u w)
    {v₁ p : ℕ} {rest : List ℕ} (st : WalkState n H v₁ p rest) :
    HamH n H v₁ rest ∨ ∃ y, y ∉ v₁ :: rest ∧ WalkState n H v₁ (lastTile v₁ rest) (rest ++ [y]) := by
  have hcm : lastTile v₁ rest ∈ rest := lastTile_mem v₁ st.ne
  have hv₁r : v₁ ∉ rest := (List.nodup_cons.mp st.nodup).1
  have hcv : lastTile v₁ rest ≠ v₁ := fun h => hv₁r (h ▸ hcm)
  have hcn : lastTile v₁ rest < n := st.lt _ (List.mem_cons_of_mem _ hcm)
  obtain ⟨y, hyN, hyp⟩ := Finset.exists_mem_ne
    (s := (Finset.range n).filter (H (lastTile v₁ rest))) (by rw [hdeg _ hcn]; omega) p
  rw [Finset.mem_filter, Finset.mem_range] at hyN
  have hcy : H (lastTile v₁ rest) y := hyN.2
  have hyc : y ≠ lastTile v₁ rest := fun h => hirr _ (h ▸ hcy)
  have hlast : lastTile v₁ (rest ++ [y]) = y := by rw [lastTile_append]; rfl
  have hpairs : pairs v₁ (rest ++ [y]) = pairs v₁ rest ++ [(lastTile v₁ rest, y)] := by
    rw [pairs_append]; rfl
  -- the neighbours of the end are `p` and `y`
  have hcnb := two_nbrs hlt hdeg hcn (hsymm _ _ st.prev) hcy (fun h => hyp h.symm)
  by_cases hyS : y ∈ v₁ :: rest
  · -- `y` is on the path, so it is the start: the path closes
    left
    have hyv : y = v₁ := by
      by_contra hyv
      exact hyp ((st.inner y hyS hyv hyc).2 (hsymm _ _ hcy))
    rw [hyv] at hcy hyp hpairs hcnb
    have hlen : 2 ≤ rest.length := by
      by_contra hl
      have h1 : rest.length = 1 := by
        have : rest.length ≠ 0 := fun h => st.ne (List.eq_nil_of_length_eq_zero h)
        omega
      exact hyp (st.prev_one h1).symm
    -- the first vertex after the start
    obtain ⟨r, rest', hrr⟩ : ∃ r rest', rest = r :: rest' := by
      cases rest with
      | nil => exact absurd rfl st.ne
      | cons r rest' => exact ⟨r, rest', rfl⟩
    have hv₁r1 : H v₁ r := st.path (v₁, r) (by rw [hrr]; simp [pairs])
    have hrc : r ≠ lastTile v₁ rest := by
      have hne' : rest' ≠ [] := by
        rintro rfl; rw [hrr] at hlen; simp at hlen
      have hin : lastTile r rest' ∈ rest' := lastTile_mem r hne'
      have hnd' : r ∉ rest' := by
        have := st.nodup; rw [hrr] at this
        exact (List.nodup_cons.mp (List.nodup_cons.mp this).2).1
      intro h
      apply hnd'
      rw [h, hrr]; exact hin
    have hv₁n : v₁ < n := st.lt v₁ List.mem_cons_self
    have hv₁nb := two_nbrs hlt hdeg hv₁n hv₁r1 (hsymm _ _ hcy) hrc
    -- the cycle contains both neighbours of each of its vertices
    have hclosed : ∀ z ∈ v₁ :: rest, ∀ w, H z w → w ∈ v₁ :: rest := by
      intro z hz w hzw
      by_cases hz1 : z = v₁
      · rw [hz1] at hzw
        rcases hv₁nb w hzw with rfl | rfl
        · rw [hrr]; simp
        · exact List.mem_cons_of_mem _ hcm
      by_cases hzc : z = lastTile v₁ rest
      · rw [hzc] at hzw
        rcases hcnb w hzw with rfl | rfl
        · exact st.prev_mem
        · exact List.mem_cons_self
      exact (st.inner z hz hz1 hzc).1 w hzw
    refine ⟨st.nodup, hlen, ?_, ?_⟩
    · intro e he
      rw [hpairs, List.mem_append] at he
      rcases he with he | he
      · exact st.path e he
      · rw [List.mem_singleton] at he; rw [he]; exact hcy
    · intro u hu
      have key : ∀ w, Relation.ReflTransGen H v₁ w → w ∈ v₁ :: rest := by
        intro w hw
        induction hw with
        | refl => exact List.mem_cons_self
        | tail _ hbc ih => exact hclosed _ ih _ hbc
      exact key u (hconn v₁ u hv₁n hu)
  · -- `y` is new: the path grows
    right
    refine ⟨y, hyS, ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have : (y :: v₁ :: rest).Nodup := List.nodup_cons.mpr ⟨hyS, st.nodup⟩
      have h2 : ((v₁ :: rest) ++ [y]).Nodup :=
        (List.perm_append_singleton y (v₁ :: rest)).nodup_iff.mpr this
      rwa [List.cons_append] at h2
    · intro z hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · exact st.lt _ List.mem_cons_self
      · exact st.lt _ (List.mem_cons_of_mem _ hz)
      · exact hyN.1
    · intro e he
      rw [hpairs, List.mem_append] at he
      rcases he with he | he
      · exact st.path e he
      · rw [List.mem_singleton] at he; rw [he]; exact hcy
    · rw [hlast]; exact hcy
    · simp [hcm]
    · intro h
      have : rest.length ≠ 0 := fun h' => st.ne (List.eq_nil_of_length_eq_zero h')
      rw [List.length_append, List.length_singleton] at h; omega
    · intro z hz hzv hzy
      rw [hlast] at hzy ⊢
      have hzS : z ∈ v₁ :: rest := by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with h | h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
        · exact absurd h hzy
      have hsub : ∀ w, w ∈ v₁ :: rest → w ∈ v₁ :: (rest ++ [y]) := by
        intro w hw
        simp only [List.mem_cons, List.mem_append] at hw ⊢
        tauto
      by_cases hzc : z = lastTile v₁ rest
      · refine ⟨fun w hw => ?_, fun _ => hzc⟩
        rw [hzc] at hw
        rcases hcnb w hw with rfl | rfl
        · exact hsub _ st.prev_mem
        · simp
      · obtain ⟨h1, -⟩ := st.inner z hzS hzv hzc
        exact ⟨fun w hw => hsub w (h1 w hw), fun hzy' => absurd (h1 y hzy') hyS⟩

theorem walk_aux (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (hdeg : ∀ v, v < n → ((Finset.range n).filter (H v)).card = 2)
    (hconn : ∀ u w, u < n → w < n → Relation.ReflTransGen H u w) :
    ∀ (k v₁ p : ℕ) (rest : List ℕ), n ≤ rest.length + 1 + k → WalkState n H v₁ p rest →
      ∃ v₁' rest', HamH n H v₁' rest'
  | 0, v₁, p, rest, hk, st => by
    rcases walk_step hsymm hirr hlt hdeg hconn st with h | ⟨y, hy, st'⟩
    · exact ⟨v₁, rest, h⟩
    · have := length_le_of_nodup st'.nodup st'.lt
      simp at this; omega
  | k + 1, v₁, p, rest, hk, st => by
    rcases walk_step hsymm hirr hlt hdeg hconn st with h | ⟨y, hy, st'⟩
    · exact ⟨v₁, rest, h⟩
    · exact walk_aux hsymm hirr hlt hdeg hconn k v₁ _ (rest ++ [y]) (by simp; omega) st'

/-- **A connected spanning subgraph in which every vertex has degree 2 is a Hamiltonian
cycle.** -/
theorem hamH_of_twoRegular (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < n ∧ w < n)
    (hdeg : ∀ v, v < n → ((Finset.range n).filter (H v)).card = 2)
    (hconn : ∀ u w, u < n → w < n → Relation.ReflTransGen H u w) (hn : 0 < n) :
    ∃ v₁ rest, HamH n H v₁ rest := by
  obtain ⟨a, ha, -⟩ := Finset.exists_mem_ne
    (s := (Finset.range n).filter (H 0)) (by rw [hdeg 0 hn]; omega) 0
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have ha0 : a ≠ 0 := fun h => hirr 0 (h ▸ ha.2)
  refine walk_aux hsymm hirr hlt hdeg hconn n 0 0 [a] (by simp) ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Ne.symm ha0]
  · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hn
    · exact ha.1
  · intro e he; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [he]; exact ha.2
  · exact ha.2
  · simp
  · intro _; rfl
  · intro z hz hz0 hza
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h | h
    · exact absurd h hz0
    · exact absurd h hza

end TwoRegular

/-- **Theorem 3 for graphs of maximum degree 3, as an equivalence.** For a simple graph `G`
with at least two vertices and maximum degree at most 3, `I(G)` can be cleared without
teleports if and only if `G` has a Hamiltonian cycle. -/
theorem solvable_iff_hamiltonian (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → ((Finset.range G.n).filter (fun w => G.adj v w = true)).card ≤ 3) :
    Solvable (boardI G) ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest := by
  constructor
  · intro hsol
    obtain ⟨H, hsub, hsymm, hconn, hdeg2⟩ := (theorem3_maxDegree3 G hG hn hdeg).2 hsol
    have hirr : ∀ u, ¬ H u u := fun u h => by
      have := hsub u u h; rw [hG.irrefl] at this; exact Bool.false_ne_true this
    have hlt : ∀ u w, H u w → u < G.n ∧ w < G.n := fun u w h => hG.lt u w (hsub u w h)
    obtain ⟨v₁, rest, hnd, hlen, hpath, hspan⟩ :=
      hamH_of_twoRegular hsymm hirr hlt hdeg2 hconn (by omega)
    exact ⟨v₁, rest, hnd, hlen, fun e he => hsub _ _ (hpath e he), hspan⟩
  · exact (theorem3_maxDegree3 G hG hn hdeg).1

end TilesProof
