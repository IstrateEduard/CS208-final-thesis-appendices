import TilesProof.OnlyIfJ
import TilesProof.Theorem2

/-!
# Theorem 5, "if": a Hamiltonian cycle gives a solution of J(G)

`research/tiles/tiles_sharing2.md`, Section 4. The walk is the first lap around the cycle
(`P_a → W → P_b → P_a'` at every vertex), then an Eulerian circuit of the plan pairs that are
left.

Both phases use one general fact (`core`): if a trail never meets two different holders of a
feature at the same tile, then every move of the trail is a standard move, and a feature leaves
a tile exactly when the trail uses a pair from that tile to another holder of the feature. The
second phase is then a variant of Theorem 2 (`planned_if`): an Euler circuit of a graph `H` of
planned pairs clears the board if every feature's holders are matched by `H`.

The gadget after the first lap is a finite table (`B1loc`, `locH`), checked by the kernel.
-/

namespace TilesProof

/-! ## The gadget after the first lap, as a finite table -/

/-- Local feature `f` on local tile `r` after the first lap, when the active pair is `p`:
the first lap deleted `al_p` from `P_lo` and `W_p`, and `be_p` from `P_hi` and `W_p`. -/
def B1loc (p r f : ℕ) : Bool :=
  locHolds r f && !(f == 21 + p && (r == lo p || r == 12 + p)) &&
    !(f == 24 + p && (r == hi p || r == 12 + p))

/-- The pairs of the plan inside a gadget that remain after the first lap: the pairs of the
private features, and `U_p Q_hi`, `U_p Q_lo` (what is left of `al_p` and `be_p`). -/
def locH (p r r' : ℕ) : Bool :=
  r != r' && ((List.range 21).any (fun f => locHolds r f && locHolds r' f) ||
    (r == 9 + p && (r' == 3 + hi p || r' == 3 + lo p)) ||
    (r' == 9 + p && (r == 3 + hi p || r == 3 + lo p)))

/-- Tiles reachable from local tile 0 in `k` rounds. -/
def reachStep (p : ℕ) (S : List ℕ) : List ℕ :=
  S ++ (List.range 15).filter (fun r => S.any (fun r' => locH p r' r))

def locReach (p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => reachStep p (locReach p k)

/-- The first lap at a vertex with ports `a` (in) and `b` (out): `P_a` and `W` share a feature,
and so do `W` and `P_b`. -/
theorem lap_share : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ b →
    (∃ f, f < 27 ∧ locHolds a f = true ∧ locHolds (12 + (a + b - 1)) f = true) ∧
    (∃ f, f < 27 ∧ locHolds (12 + (a + b - 1)) f = true ∧ locHolds b f = true) := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- No feature is on `P_a`, `W` and `P_b`. -/
theorem lap_three : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ b → ∀ f, f < 27 →
    ¬ (locHolds a f = true ∧ locHolds (12 + (a + b - 1)) f = true ∧ locHolds b f = true) := by
  decide

/-- What the first lap leaves of the gadget. -/
theorem lap_B1 : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ b → ∀ r, r < 15 → ∀ f, f < 27 →
    (locHolds r f && !((r == a || r == b) && locHolds (12 + (a + b - 1)) f) &&
      !(r == 12 + (a + b - 1) && (locHolds a f || locHolds b f))) = B1loc (a + b - 1) r f := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem lap_B1' : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ b → ∀ r, r < 15 → ∀ f, f < 27 →
    (B1loc (a + b - 1) r f = true ↔ locHolds r f = true ∧
      ¬ (((r = a ∨ r = b) ∧ locHolds (12 + (a + b - 1)) f = true) ∨
        (r = 12 + (a + b - 1) ∧ (locHolds a f = true ∨ locHolds b f = true)))) := by
  decide

theorem lohi_of : ∀ a, a < 3 → ∀ b, b < 3 → a ≠ b → a + b - 1 < 3 ∧
    ((a = lo (a + b - 1) ∧ b = hi (a + b - 1)) ∨ (a = hi (a + b - 1) ∧ b = lo (a + b - 1))) := by
  decide

theorem locH_symm : ∀ p, p < 3 → ∀ r, r < 15 → ∀ r', r' < 15 → locH p r r' = locH p r' r := by
  decide

theorem locH_irr (p r : ℕ) : locH p r r = false := by simp [locH]

/-- Every remaining pair still shares a feature. -/
theorem locH_L : ∀ p, p < 3 → ∀ r, r < 15 → ∀ r', r' < 15 → locH p r r' = true →
    ∃ f, f < 27 ∧ B1loc p r f = true ∧ B1loc p r' f = true := by
  decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- At every tile, the remaining pairs meet each feature's other holders at most once. -/
theorem locH_U : ∀ p, p < 3 → ∀ f, f < 27 → ∀ x, x < 15 → B1loc p x f = true →
    ∀ y, y < 15 → B1loc p y f = true → ∀ z, z < 15 → B1loc p z f = true →
    locH p x y = true → locH p x z = true → y = z := by
  decide +kernel

/-- Every feature left on a tile has a remaining pair to another of its holders. -/
theorem locH_E : ∀ p, p < 3 → ∀ f, f < 27 → ∀ x, x < 15 → B1loc p x f = true →
    ∃ y, y < 15 ∧ B1loc p y f = true ∧ locH p x y = true := by
  decide

theorem locH_h : ∀ p, p < 3 → ∀ k, k < 3 → locH p k (3 + k) = true := by decide

/-- **Degrees** after the first lap are even: the `Q` tiles of the two cycle ports also have
the pair `Q Q'` of their cycle edge. -/
theorem locH_deg : ∀ p, p < 3 → ∀ r, r < 15 →
    (((Finset.range 15).filter (fun r' => locH p r r' = true)).card +
      (if r = 3 + lo p ∨ r = 3 + hi p then 1 else 0)) % 2 = 0 := by
  decide

/-- **Connected** inside the gadget. -/
theorem locH_conn : ∀ p, p < 3 → ∀ r, r < 15 → r ∈ locReach p 4 := by decide

/-! ## Following one feature along a trail -/

open Classical

theorem evolve_keep : ∀ (h : ℕ → Bool) (P : List (ℕ × ℕ)) (X : ℕ), h X = true →
    (∀ e ∈ P, (e.1 = X → h e.2 = false) ∧ (e.2 = X → h e.1 = false)) → evolve h P X = true
  | _, [], _, hX, _ => hX
  | h, e :: P, X, hX, hP => by
    obtain ⟨h1, h2⟩ := hP e List.mem_cons_self
    rw [evolve]
    apply evolve_keep _ P X
    · by_cases hx1 : X = e.1
      · have : h e.2 = false := h1 hx1.symm
        simp [hX, this]
      · by_cases hx2 : X = e.2
        · have : h e.1 = false := h2 hx2.symm
          simp [hX, this]
        · simp [hX, hx1, hx2]
    · intro e' he'
      obtain ⟨h1', h2'⟩ := hP e' (List.mem_cons_of_mem _ he')
      constructor
      · intro hx; simp [h1' hx]
      · intro hx; simp [h2' hx]

theorem evolve_false_of (h : ℕ → Bool) (P : List (ℕ × ℕ)) (X : ℕ) (hX : h X = false) :
    evolve h P X = false := by
  cases hc : evolve h P X
  · rfl
  · have := evolve_le h P X hc
    rw [hX] at this
    exact absurd this (by simp)

theorem evolve_kill (h : ℕ → Bool) (P₁ P₂ : List (ℕ × ℕ)) (e : ℕ × ℕ) {X : ℕ}
    (hX : X = e.1 ∨ X = e.2) (h1 : evolve h P₁ e.1 = true) (h2 : evolve h P₁ e.2 = true) :
    evolve h (P₁ ++ e :: P₂) X = false := by
  rw [evolve_append]
  simp only [evolve]
  apply evolve_false_of
  have : decide (X = e.1 ∨ X = e.2) = true := decide_eq_true hX
  simp [h1, h2, this]

theorem length_run : ∀ (b : Board) (x : ℕ) (ys : List ℕ), (run b x ys).length = b.length
  | _, _, [] => rfl
  | b, x, y :: ys => by rw [run, length_run (move b x y) y ys, length_move]

section Core

variable {b : Board}

theorem ne_prefix {x : ℕ} {ys : List ℕ} (hnd : (edges x ys).Nodup) {P₁ P₂ : List (ℕ × ℕ)}
    {e : ℕ × ℕ} (hP : pairs x ys = P₁ ++ e :: P₂) : ∀ e' ∈ P₁, s(e'.1, e'.2) ≠ s(e.1, e.2) := by
  intro e' he' heq
  rw [edges_eq_map_pairs, hP, List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 _ (List.mem_map.mpr ⟨e', he', rfl⟩) _ (by simp) heq

/-- Before the trail uses the pair `e`, a feature on both of its tiles is still on them. -/
theorem core_keep {x : ℕ} {ys : List ℕ} (hnd : (edges x ys).Nodup)
    (hU : ∀ f X Y Z, (tile b X).testBit f = true → (tile b Y).testBit f = true →
      (tile b Z).testBit f = true → s(X, Y) ∈ edges x ys → s(X, Z) ∈ edges x ys → Y = Z)
    {P₁ P₂ : List (ℕ × ℕ)} {e : ℕ × ℕ} (hP : pairs x ys = P₁ ++ e :: P₂) {f : ℕ} (X : ℕ)
    (hX : X = e.1 ∨ X = e.2) (hf1 : (tile b e.1).testBit f = true)
    (hf2 : (tile b e.2).testBit f = true) :
    evolve (fun u => (tile b u).testBit f) P₁ X = true := by
  have hne := ne_prefix hnd hP
  have hmem : ∀ e' ∈ P₁, s(e'.1, e'.2) ∈ edges x ys := fun e' he' =>
    mem_edges_of_mem_pairs (by rw [hP]; exact List.mem_append_left _ he')
  have heE : s(e.1, e.2) ∈ edges x ys :=
    mem_edges_of_mem_pairs (by rw [hP]; simp)
  -- the other tile of `e`
  obtain ⟨Y, hXY, hY⟩ : ∃ Y, s(X, Y) = s(e.1, e.2) ∧ (tile b Y).testBit f = true := by
    rcases hX with rfl | rfl
    · exact ⟨e.2, rfl, hf2⟩
    · exact ⟨e.1, Sym2.eq_swap, hf1⟩
  have hfX : (tile b X).testBit f = true := by rcases hX with rfl | rfl <;> assumption
  apply evolve_keep _ _ X hfX
  intro e' he'
  constructor
  · intro h1
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have hZ := hU f X Y e'.2 hfX hY hc (by rw [hXY]; exact heE) (by rw [← h1]; exact hmem e' he')
    apply hne e' he'
    rw [← hXY, ← h1, hZ]
  · intro h2
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have hZ := hU f X Y e'.1 hfX hY hc (by rw [hXY]; exact heE)
      (by rw [← h2, Sym2.eq_swap]; exact hmem e' he')
    apply hne e' he'
    rw [← hXY, ← h2, hZ, Sym2.eq_swap]

/-- **The trail lemma.** If no tile meets two different holders of a feature along the
trail, and every pair of the trail shares a feature at the start, then every move is
standard, and at the end a feature is on a tile exactly when it was there at the start and the
trail never joined that tile to another holder of the feature. -/
theorem core {x : ℕ} {ys : List ℕ} (hnd : (edges x ys).Nodup)
    (hne : ∀ e ∈ pairs x ys, e.1 ≠ e.2)
    (hL : ∀ e ∈ pairs x ys, ∃ f, (tile b e.1).testBit f = true ∧ (tile b e.2).testBit f = true)
    (hU : ∀ f X Y Z, (tile b X).testBit f = true → (tile b Y).testBit f = true →
      (tile b Z).testBit f = true → s(X, Y) ∈ edges x ys → s(X, Z) ∈ edges x ys → Y = Z) :
    AllStd b x ys ∧ ∀ X f, (tile (run b x ys) X).testBit f = true ↔
      (tile b X).testBit f = true ∧ ¬ ∃ Y, (tile b Y).testBit f = true ∧ s(X, Y) ∈ edges x ys := by
  refine ⟨?_, ?_⟩
  · have hstd : ∀ l₂ l₁, l₁ ++ l₂ = ys → AllStd (run b x l₁) (lastTile x l₁) l₂ := by
      intro l₂
      induction l₂ with
      | nil => intro _ _; trivial
      | cons v l₂ ih =>
        intro l₁ hl
        have hP : pairs x ys = pairs x l₁ ++ (lastTile x l₁, v) :: pairs v l₂ := by
          rw [← hl, pairs_append]; rfl
        have he : (lastTile x l₁, v) ∈ pairs x ys := by rw [hP]; simp
        refine ⟨⟨hne _ he, fun h0 => ?_⟩, ?_⟩
        · obtain ⟨f, hf1, hf2⟩ := hL _ he
          have k1 := core_keep hnd hU hP (lastTile x l₁) (Or.inl rfl) hf1 hf2
          have k2 := core_keep hnd hU hP v (Or.inr rfl) hf1 hf2
          have hcf : (common (run b x l₁) (lastTile x l₁) v).testBit f = true := by
            rw [common, Nat.testBit_land, testBit_run, testBit_run, k1, k2]; rfl
          rw [h0, Nat.zero_testBit] at hcf
          exact Bool.false_ne_true hcf
        · have := ih (l₁ ++ [v]) (by rw [← hl]; simp)
          rw [run_append, lastTile_append] at this
          exact this
    exact hstd ys [] rfl
  · intro X f
    rw [testBit_run]
    constructor
    · intro hfin
      refine ⟨evolve_le _ _ X hfin, ?_⟩
      rintro ⟨Y, hY, hXY⟩
      rw [edges_eq_map_pairs, List.mem_map] at hXY
      obtain ⟨e, he, hee⟩ := hXY
      obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem he
      have hX0 := evolve_le _ _ X hfin
      have hXe : X = e.1 ∨ X = e.2 := by
        rcases Sym2.eq_iff.mp hee with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      have hfe : (tile b e.1).testBit f = true ∧ (tile b e.2).testBit f = true := by
        rcases Sym2.eq_iff.mp hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨hX0, hY⟩
        · rw [h1, h2]; exact ⟨hY, hX0⟩
      have k1 := core_keep hnd hU hP e.1 (Or.inl rfl) hfe.1 hfe.2
      have k2 := core_keep hnd hU hP e.2 (Or.inr rfl) hfe.1 hfe.2
      rw [hP, evolve_kill _ P₁ P₂ e hXe k1 k2] at hfin
      exact Bool.false_ne_true hfin
    · rintro ⟨h0, hno⟩
      apply evolve_keep _ _ X h0
      intro e he
      constructor
      · intro h1
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact hno ⟨e.2, hc, by rw [← h1]; exact mem_edges_of_mem_pairs he⟩
      · intro h2
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact hno ⟨e.1, hc, by rw [← h2, Sym2.eq_swap]; exact mem_edges_of_mem_pairs he⟩

/-- **Theorem 2 with a plan.** Let `H` be a graph on the tiles with all degrees even, connected,
such that every pair of `H` shares a feature, and every holder of a feature has exactly one
`H`-neighbour among the other holders. Then an Euler circuit of `H` from any tile clears the
board. -/
theorem planned_if (H : ℕ → ℕ → Prop) (hsymm : ∀ u w, H u w → H w u) (hirr : ∀ u, ¬ H u u)
    (hlt : ∀ u w, H u w → u < b.length ∧ w < b.length) (x : ℕ)
    (heven : ∀ z, z < b.length → ((Finset.range b.length).filter (H z)).card % 2 = 0)
    (hconn : ∀ X, X < b.length → Relation.ReflTransGen H x X)
    (hL : ∀ X Y, H X Y → ∃ f, (tile b X).testBit f = true ∧ (tile b Y).testBit f = true)
    (hU : ∀ f X Y Z, (tile b X).testBit f = true → (tile b Y).testBit f = true →
      (tile b Z).testBit f = true → H X Y → H X Z → Y = Z)
    (hE : ∀ f X, (tile b X).testBit f = true → ∃ Y, (tile b Y).testBit f = true ∧ H X Y) :
    ∃ ys, AllStd b x ys ∧ Cleared (run b x ys) := by
  obtain ⟨ys, hadj, hnd, -, hsat⟩ := trail_aux hsymm hirr hlt (b.length.choose 2) x []
    (by simp) (by simp [pairs]) (by simp [edges]) (fun z hz => by rw [heven z hz]; simp [edges])
  have key : ∀ w, Relation.ReflTransGen H x w → w ∈ x :: ys := by
    intro w hw
    induction hw with
    | refl => exact List.mem_cons_self
    | tail _ hbc ih => exact mem_of_mem_edges (hsat _ ih _ hbc) _ (Sym2.mem_mk_right _ _)
  have hall : ∀ X Y, H X Y → s(X, Y) ∈ edges x ys := fun X Y h =>
    hsat X (key X (hconn X (hlt X Y h).1)) Y h
  have hedge : ∀ X Y, s(X, Y) ∈ edges x ys → H X Y := by
    intro X Y hXY
    rw [edges_eq_map_pairs, List.mem_map] at hXY
    obtain ⟨e, he, hee⟩ := hXY
    have hH := hadj e he
    rcases Sym2.eq_iff.mp hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hH
    · rw [← h1, ← h2]; exact hsymm _ _ hH
  obtain ⟨hstd, hfin⟩ := core (b := b) hnd
    (fun e he h => hirr e.1 (by have := hadj e he; rw [← h] at this; exact this))
    (fun e he => hL _ _ (hadj e he))
    (fun f X Y Z h1 h2 h3 hXY hXZ => hU f X Y Z h1 h2 h3 (hedge _ _ hXY) (hedge _ _ hXZ))
  refine ⟨ys, hstd, fun X => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro f
  rw [Nat.zero_testBit]
  cases h : (tile (run b x ys) X).testBit f
  · rfl
  · obtain ⟨h0, hno⟩ := (hfin X f).mp h
    obtain ⟨Y, hY, hXY⟩ := hE f X h0
    exact absurd ⟨Y, hY, hall X Y hXY⟩ hno

end Core

/-! ## The Hamiltonian cycle as a successor function -/

section Cycle

/-- The next vertex of the cycle `L` (after the last one comes the first). -/
def sc (L : List ℕ) (c : ℕ) : ℕ :=
  if L.idxOf c + 1 = L.length then L.getD 0 0 else L.getD (L.idxOf c + 1) 0

/-- The previous vertex of the cycle `L`. -/
def pr (L : List ℕ) (c : ℕ) : ℕ :=
  if L.idxOf c = 0 then L.getD (L.length - 1) 0 else L.getD (L.idxOf c - 1) 0

variable {L : List ℕ}

theorem getD_idxOf {c : ℕ} (hc : c ∈ L) : L.getD (L.idxOf c) 0 = c := by
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hc), List.getElem_idxOf]

theorem idxOf_getD (hnd : L.Nodup) {k : ℕ} (hk : k < L.length) : L.idxOf (L.getD k 0) = k := by
  rw [List.getD_eq_getElem _ _ hk, List.Nodup.idxOf_getElem hnd]

theorem getD_mem {k : ℕ} (hk : k < L.length) : L.getD k 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

theorem getD_inj (hnd : L.Nodup) {j k : ℕ} (hj : j < L.length) (hk : k < L.length)
    (h : L.getD j 0 = L.getD k 0) : j = k := by
  rw [← idxOf_getD hnd hj, ← idxOf_getD hnd hk, h]

theorem sc_mem {c : ℕ} (hc : c ∈ L) : sc L c ∈ L := by
  have := List.idxOf_lt_length_of_mem hc
  unfold sc; split_ifs <;> exact getD_mem (by omega)

theorem pr_mem {c : ℕ} (hc : c ∈ L) : pr L c ∈ L := by
  have := List.idxOf_lt_length_of_mem hc
  unfold pr; split_ifs <;> exact getD_mem (by omega)

theorem idxOf_sc (hnd : L.Nodup) {c : ℕ} (hc : c ∈ L) :
    L.idxOf (sc L c) = if L.idxOf c + 1 = L.length then 0 else L.idxOf c + 1 := by
  have := List.idxOf_lt_length_of_mem hc
  unfold sc; split_ifs <;> exact idxOf_getD hnd (by omega)

theorem idxOf_pr (hnd : L.Nodup) {c : ℕ} (hc : c ∈ L) :
    L.idxOf (pr L c) = if L.idxOf c = 0 then L.length - 1 else L.idxOf c - 1 := by
  have := List.idxOf_lt_length_of_mem hc
  unfold pr; split_ifs <;> exact idxOf_getD hnd (by omega)

theorem pr_sc (hnd : L.Nodup) {c : ℕ} (hc : c ∈ L) : pr L (sc L c) = c := by
  have := List.idxOf_lt_length_of_mem hc
  have hi := idxOf_sc hnd hc
  unfold pr
  rw [hi]
  split_ifs with h1 h2 h2 <;> first
    | (exfalso; omega)
    | (conv_rhs => rw [← getD_idxOf hc]); congr 1; try omega

theorem sc_pr (hnd : L.Nodup) {c : ℕ} (hc : c ∈ L) : sc L (pr L c) = c := by
  have := List.idxOf_lt_length_of_mem hc
  have hi := idxOf_pr hnd hc
  unfold sc
  rw [hi]
  split_ifs with h1 h2 h2 <;> first
    | (exfalso; omega)
    | (conv_rhs => rw [← getD_idxOf hc]); congr 1; try omega

theorem pr_ne_sc (hnd : L.Nodup) (h3 : 3 ≤ L.length) {c : ℕ} (hc : c ∈ L) : pr L c ≠ sc L c := by
  have := List.idxOf_lt_length_of_mem hc
  intro h
  unfold pr sc at h
  split_ifs at h with h1 h2 h2 <;> have := getD_inj hnd (by omega) (by omega) h <;> omega

theorem getD_sc (hnd : L.Nodup) {k : ℕ} (hk : k + 1 < L.length) :
    sc L (L.getD k 0) = L.getD (k + 1) 0 := by
  unfold sc
  rw [idxOf_getD hnd (by omega), if_neg (by omega)]

/-- Walking along the cycle from its first vertex reaches every vertex. -/
theorem reach_sc (hnd : L.Nodup) {c : ℕ} (hc : c ∈ L) :
    Relation.ReflTransGen (fun u w => w = sc L u) (L.getD 0 0) c := by
  have key : ∀ k, k < L.length → Relation.ReflTransGen (fun u w => w = sc L u) (L.getD 0 0) (L.getD k 0) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).tail (getD_sc hnd hk).symm
  rw [← getD_idxOf hc]
  exact key _ (List.idxOf_lt_length_of_mem hc)

theorem mem_pairs_getD : ∀ (x : ℕ) (l : List ℕ) (j : ℕ), j < l.length →
    ((x :: l).getD j 0, l.getD j 0) ∈ pairs x l
  | _, [], _, hj => by simp at hj
  | x, y :: l, 0, _ => by simp [pairs]
  | x, y :: l, j + 1, hj => by
    rw [pairs, List.getD_cons_succ, List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (mem_pairs_getD y l j (by simp at hj; omega))

theorem getD_of_mem_pairs : ∀ (x : ℕ) (l : List ℕ) (e : ℕ × ℕ), e ∈ pairs x l →
    ∃ j, j < l.length ∧ e = ((x :: l).getD j 0, l.getD j 0)
  | _, [], _, he => by simp [pairs] at he
  | x, y :: l, e, he => by
    rw [pairs, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := getD_of_mem_pairs y l e he
      exact ⟨j + 1, by simp; omega, by simp⟩

end Cycle

/-- A Hamiltonian cycle, as the list of its vertices. -/
structure IsCyc (G : Graph) (L : List ℕ) : Prop where
  nodup : L.Nodup
  three : 3 ≤ L.length
  lt : ∀ c ∈ L, c < G.n
  adj : ∀ c ∈ L, G.adj c (sc L c) = true
  all : ∀ u, u < G.n → u ∈ L

theorem isCyc_of_ham {G : Graph} (hG : G.Simple) {v₁ : ℕ} {rest : List ℕ}
    (hH : HamiltonianCycle G v₁ rest) : IsCyc G (v₁ :: rest) := by
  obtain ⟨hnd, h2, hadj, hall⟩ := hH
  have hlen : (v₁ :: rest).length = rest.length + 1 := rfl
  have hadj' : ∀ c ∈ v₁ :: rest, G.adj c (sc (v₁ :: rest) c) = true := by
    intro c hc
    have hi := List.idxOf_lt_length_of_mem hc
    rw [hlen] at hi
    have hm := mem_pairs_getD v₁ (rest ++ [v₁]) ((v₁ :: rest).idxOf c) (by simp; omega)
    have h1 : (v₁ :: (rest ++ [v₁])).getD ((v₁ :: rest).idxOf c) 0 = c := by
      rw [← List.cons_append, List.getD_append _ _ _ _ (by simp; omega), getD_idxOf hc]
    have h2' : (rest ++ [v₁]).getD ((v₁ :: rest).idxOf c) 0 = sc (v₁ :: rest) c := by
      unfold sc
      rw [hlen]
      split_ifs with h
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [show (v₁ :: rest).idxOf c - rest.length = 0 by omega]
      · rw [List.getD_append _ _ _ _ (by omega), List.getD_cons_succ]
    have := hadj _ hm
    rw [h1, h2'] at this
    exact this
  refine ⟨hnd, by simp; omega, fun c hc => ?_, hadj', hall⟩
  exact (hG.lt _ _ (hadj' c hc)).1

/-! ## The first lap -/

section Lap

variable (G : Graph) (L : List ℕ)

/-- `P` tile of the port towards the previous vertex. -/
def Pp (c : ℕ) : ℕ := 15 * c + port G c (pr L c)
/-- `P` tile of the port towards the next vertex. -/
def Ps (c : ℕ) : ℕ := 15 * c + port G c (sc L c)
/-- The active pair at `c`: the pair of its two cycle ports. -/
def actJ (c : ℕ) : ℕ := port G c (pr L c) + port G c (sc L c) - 1
/-- The `W` tile of the active pair. -/
def Wt (c : ℕ) : ℕ := 15 * c + 12 + actJ G L c
def Qp (c : ℕ) : ℕ := 15 * c + 3 + port G c (pr L c)
def Qs (c : ℕ) : ℕ := 15 * c + 3 + port G c (sc L c)

/-- At `c`: `W`, then `P` towards the next vertex, then `P` of the next vertex. -/
def lapSeg (c : ℕ) : List ℕ := [Wt G L c, Ps G L c, Pp G L (sc L c)]

def lapOf (seg : ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: l => seg c ++ lapOf seg l

/-- The moves of the first lap, segment by segment. -/
def lapPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | c :: l => (Pp G L c, Wt G L c) :: (Wt G L c, Ps G L c) :: (Ps G L c, Pp G L (sc L c)) ::
      lapPairs l

theorem pairs_lapOf : ∀ (c : ℕ) (l : List ℕ), (∀ e ∈ pairs c l, e.2 = sc L e.1) →
    pairs (Pp G L c) (lapOf (lapSeg G L) (c :: l)) = lapPairs G L (c :: l)
  | c, [], _ => by simp [lapOf, lapSeg, pairs, lapPairs]
  | c, d :: l, h => by
    have hd : d = sc L c := h (c, d) (by simp [pairs])
    have ih := pairs_lapOf d l (fun e he => h e (by simp [pairs, he]))
    rw [lapOf, pairs_append]
    have hlast : lastTile (Pp G L c) (lapSeg G L c) = Pp G L d := by
      rw [hd]; rfl
    rw [hlast, ih]
    simp [lapSeg, pairs, lapPairs]

end Lap

/-! ## The first lap on J(G) -/

section JLap

variable {G : Graph} {L : List ℕ}

theorem cyc_facts (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) {c : ℕ}
    (hc : c ∈ L) :
    c < G.n ∧ G.adj c (sc L c) = true ∧ G.adj c (pr L c) = true ∧
    port G c (pr L c) < 3 ∧ port G c (sc L c) < 3 ∧ port G c (pr L c) ≠ port G c (sc L c) ∧
    sc L c ≠ c ∧ pr L c ≠ c ∧ pr L c ≠ sc L c ∧ sc L c ∈ L ∧ pr L c ∈ L ∧
    pr L (sc L c) = c ∧ sc L (pr L c) = c := by
  have h1 := hC.adj c hc
  have hp := pr_mem hc
  have h2 : G.adj c (pr L c) = true := by
    have := hC.adj _ hp
    rw [sc_pr hC.nodup hc] at this
    rw [hG.symm]; exact this
  have hne := pr_ne_sc hC.nodup hC.three hc
  refine ⟨hC.lt c hc, h1, h2, port_lt_three G hG hdeg h2, port_lt_three G hG hdeg h1,
    fun h => hne (port_inj G h2 h1 h), fun h => ?_, fun h => ?_, hne, sc_mem hc, hp,
    pr_sc hC.nodup hc, sc_pr hC.nodup hc⟩
  · have := hG.irrefl c
    rw [h] at h1
    simp [h1] at this
  · have := hG.irrefl c
    rw [h] at h2
    simp [h2] at this

theorem holdsJ_self (hc : c < G.n) {r f : ℕ} (hr : r < 15) (hf : f < 27) :
    holdsJ G (15 * c + r) (27 * c + f) = locHolds r f := by
  rw [holdsJ_int G (by omega) hc hf]
  have e1 : (15 * c + r) / 15 = c := by omega
  have e2 : (15 * c + r) % 15 = r := by omega
  simp [e1, e2]

theorem Wt_eq (c : ℕ) : Wt G L c = 15 * c + (12 + actJ G L c) := by unfold Wt; omega

/-- `W` tiles carry only features of their own gadget. -/
theorem holdsJ_W (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    {c f : ℕ} (hc : c ∈ L) (h : holdsJ G (Wt G L c) f = true) :
    ∃ f', f' < 27 ∧ f = 27 * c + f' ∧ locHolds (12 + actJ G L c) f' = true := by
  obtain ⟨-, -, -, ha, hb, hab, -⟩ := cyc_facts hG hdeg hC hc
  have hact : actJ G L c < 3 := by unfold actJ; omega
  rw [holdsJ_iff] at h
  obtain ⟨-, h⟩ := h
  have e1 : Wt G L c / 15 = c := by rw [Wt_eq]; omega
  have e2 : Wt G L c % 15 = 12 + actJ G L c := by rw [Wt_eq]; omega
  rcases h with ⟨-, hf, hl⟩ | ⟨h6, -⟩
  · refine ⟨f % 27, Nat.mod_lt _ (by omega), by rw [e1] at hf; omega, ?_⟩
    rw [e2] at hl; exact hl
  · rw [e2] at h6; omega

theorem mem_lapPairs (e : ℕ × ℕ) : ∀ l : List ℕ, e ∈ lapPairs G L l ↔
    ∃ c ∈ l, e = (Pp G L c, Wt G L c) ∨ e = (Wt G L c, Ps G L c) ∨
      e = (Ps G L c, Pp G L (sc L c))
  | [] => by simp [lapPairs]
  | c :: l => by
    rw [lapPairs]
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨c, List.mem_cons_self, Or.inl h⟩
      rcases List.mem_cons.mp h with h | h
      · exact ⟨c, List.mem_cons_self, Or.inr (Or.inl h)⟩
      rcases List.mem_cons.mp h with h | h
      · exact ⟨c, List.mem_cons_self, Or.inr (Or.inr h)⟩
      obtain ⟨d, hd, h⟩ := (mem_lapPairs e l).mp h
      exact ⟨d, List.mem_cons_of_mem _ hd, h⟩
    · rintro ⟨d, hd, h⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · rcases h with h | h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl h)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          ((mem_lapPairs e l).mpr ⟨d, hd, h⟩)))

/-- The pairs of tiles of the first lap. -/
def lapE (G : Graph) (L : List ℕ) : List (Sym2 ℕ) := (lapPairs G L L).map (fun e => s(e.1, e.2))

theorem seg_mem {c : ℕ} (hc : c ∈ L) :
    s(Pp G L c, Wt G L c) ∈ lapE G L ∧ s(Wt G L c, Ps G L c) ∈ lapE G L ∧
      s(Ps G L c, Pp G L (sc L c)) ∈ lapE G L := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [lapE, List.mem_map]
  · exact ⟨_, (mem_lapPairs _ L).mpr ⟨c, hc, Or.inl rfl⟩, rfl⟩
  · exact ⟨_, (mem_lapPairs _ L).mpr ⟨c, hc, Or.inr (Or.inl rfl)⟩, rfl⟩
  · exact ⟨_, (mem_lapPairs _ L).mpr ⟨c, hc, Or.inr (Or.inr rfl)⟩, rfl⟩

/-- The two lap-neighbours of a tile, by the kind of tile. -/
theorem lap_nbr (hC : IsCyc G L) {X Y : ℕ} (h : s(X, Y) ∈ lapE G L) :
    ∃ g ∈ L, (X = Wt G L g ∧ (Y = Pp G L g ∨ Y = Ps G L g)) ∨
      (X = Pp G L g ∧ (Y = Wt G L g ∨ Y = Ps G L (pr L g))) ∨
      (X = Ps G L g ∧ (Y = Wt G L g ∨ Y = Pp G L (sc L g))) := by
  rw [lapE, List.mem_map] at h
  obtain ⟨e, he, hee⟩ := h
  obtain ⟨c, hc, hce⟩ := (mem_lapPairs e L).mp he
  rcases hce with rfl | rfl | rfl <;> rcases Sym2.eq_iff.mp hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨c, hc, Or.inr (Or.inl ⟨h1.symm, Or.inl h2.symm⟩)⟩
  · exact ⟨c, hc, Or.inl ⟨h2.symm, Or.inl h1.symm⟩⟩
  · exact ⟨c, hc, Or.inl ⟨h1.symm, Or.inr h2.symm⟩⟩
  · exact ⟨c, hc, Or.inr (Or.inr ⟨h2.symm, Or.inl h1.symm⟩)⟩
  · exact ⟨c, hc, Or.inr (Or.inr ⟨h1.symm, Or.inr h2.symm⟩)⟩
  · refine ⟨sc L c, sc_mem hc, Or.inr (Or.inl ⟨h2.symm, Or.inr ?_⟩)⟩
    rw [pr_sc hC.nodup hc]; exact h1.symm

theorem lap_nodup (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ l : List ℕ, l.Nodup → (∀ c ∈ l, c ∈ L) →
      ((lapPairs G L l).map (fun e => s(e.1, e.2))).Nodup := by
  -- two pairs of the lap at different vertices, or different pairs at one vertex, differ
  have key : ∀ c d, c ∈ L → d ∈ L → ∀ e e' : ℕ × ℕ,
      (e = (Pp G L c, Wt G L c) ∨ e = (Wt G L c, Ps G L c) ∨ e = (Ps G L c, Pp G L (sc L c))) →
      (e' = (Pp G L d, Wt G L d) ∨ e' = (Wt G L d, Ps G L d) ∨ e' = (Ps G L d, Pp G L (sc L d))) →
      s(e.1, e.2) = s(e'.1, e'.2) → c = d ∧ e = e' := by
    intro c d hc hd e e' he he' h
    obtain ⟨-, -, -, hc1, hc2, hc3, -, -, hc4, hcs, -, hc5, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨-, -, -, hd1, hd2, hd3, -, -, hd4, hds, -, hd5, -⟩ := cyc_facts hG hdeg hC hd
    obtain ⟨-, -, -, hcs1, -⟩ := cyc_facts hG hdeg hC hcs
    obtain ⟨-, -, -, hds1, -⟩ := cyc_facts hG hdeg hC hds
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Pp, Wt, Ps, actJ] at h1 h2 <;>
      first
        | (exfalso; omega)
        | (have e1 : c = d := by omega
           subst e1
           first | exact ⟨rfl, rfl⟩ | (exfalso; omega))
        | (have e1 : c = sc L d := by omega
           have e2 : sc L c = d := by omega
           exfalso
           exact hc4 (by rw [e2, e1, hd5]))
  intro l
  induction l with
  | nil => intro _ _; simp [lapPairs]
  | cons c l ih =>
    intro hnd hsub
    rw [List.nodup_cons] at hnd
    have hc := hsub c List.mem_cons_self
    have hrest := ih hnd.2 (fun d hd => hsub d (List.mem_cons_of_mem _ hd))
    have hout : ∀ e, (e = (Pp G L c, Wt G L c) ∨ e = (Wt G L c, Ps G L c) ∨
        e = (Ps G L c, Pp G L (sc L c))) →
        s(e.1, e.2) ∉ (lapPairs G L l).map (fun e => s(e.1, e.2)) := by
      intro e he hm
      rw [List.mem_map] at hm
      obtain ⟨e', he', hee⟩ := hm
      obtain ⟨d, hd, hde⟩ := (mem_lapPairs e' l).mp he'
      have := key c d hc (hsub d (List.mem_cons_of_mem _ hd)) e e' he hde hee.symm
      exact hnd.1 (this.1 ▸ hd)
    obtain ⟨-, -, -, hc1, hc2, hc3, -, -, -, hcs, -, -, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨-, -, -, hcs1, -⟩ := cyc_facts hG hdeg hC hcs
    simp only [lapPairs, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨?_, ?_, ?_, hrest⟩
    · rintro (h | h | h)
      · have := congrArg Prod.fst (key c c hc hc _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) h).2
        simp only [Pp, Wt, actJ] at this; omega
      · have := congrArg Prod.fst (key c c hc hc _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) h).2
        simp only [Pp, Ps] at this; omega
      · exact hout _ (Or.inl rfl) h
    · rintro (h | h)
      · have := congrArg Prod.fst
          (key c c hc hc _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) h).2
        simp only [Wt, Ps, actJ] at this; omega
      · exact hout _ (Or.inr (Or.inl rfl)) h
    · exact hout _ (Or.inr (Or.inr rfl))

end JLap

/-! ## The first lap is a play, and what it leaves -/

section Phase1

variable {G : Graph} {L : List ℕ}

theorem lap_pairs {c₀ : ℕ} {l : List ℕ} (hC : IsCyc G (c₀ :: l)) :
    pairs (Pp G (c₀ :: l) c₀) (lapOf (lapSeg G (c₀ :: l)) (c₀ :: l)) =
      lapPairs G (c₀ :: l) (c₀ :: l) := by
  apply pairs_lapOf
  intro e he
  obtain ⟨j, hj, rfl⟩ := getD_of_mem_pairs c₀ l e he
  show l.getD j 0 = sc (c₀ :: l) ((c₀ :: l).getD j 0)
  rw [getD_sc hC.nodup (by simp only [List.length_cons]; omega), List.getD_cons_succ]

theorem lap_ne (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ e ∈ lapPairs G L L, e.1 ≠ e.2 := by
  intro e he
  obtain ⟨c, hc, hce⟩ := (mem_lapPairs e L).mp he
  obtain ⟨-, -, -, ha, hb, hab, hsn, -, -, hcs, -⟩ := cyc_facts hG hdeg hC hc
  obtain ⟨-, -, -, hsa, -⟩ := cyc_facts hG hdeg hC hcs
  rcases hce with rfl | rfl | rfl <;> simp only [Pp, Wt, Ps, actJ] <;> omega

/-- Every move of the first lap is between two tiles that share a feature. -/
theorem lap_L (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ e ∈ lapPairs G L L,
      ∃ f, (tile (boardJ G) e.1).testBit f = true ∧ (tile (boardJ G) e.2).testBit f = true := by
  intro e he
  obtain ⟨c, hc, hce⟩ := (mem_lapPairs e L).mp he
  obtain ⟨hcn, hsc, -, ha, hb, hab, -, -, -, hcs, -, hps, -⟩ := cyc_facts hG hdeg hC hc
  have hact : 12 + actJ G L c < 15 := by unfold actJ; omega
  have hms := port_lt_three G hG hdeg (show G.adj (sc L c) c = true by rw [hG.symm]; exact hsc)
  obtain ⟨f1, hf1, h1a, h1w⟩ := (lap_share _ ha _ hb hab).1
  obtain ⟨f2, hf2, h2w, h2b⟩ := (lap_share _ ha _ hb hab).2
  simp only [testBit_boardJ]
  rcases hce with rfl | rfl | rfl
  · refine ⟨27 * c + f1, ?_, ?_⟩
    · show holdsJ G (15 * c + port G c (pr L c)) (27 * c + f1) = true
      rw [holdsJ_self hcn (by omega) hf1]; exact h1a
    · show holdsJ G (Wt G L c) (27 * c + f1) = true
      rw [Wt_eq, holdsJ_self hcn hact hf1]; unfold actJ; exact h1w
  · refine ⟨27 * c + f2, ?_, ?_⟩
    · show holdsJ G (Wt G L c) (27 * c + f2) = true
      rw [Wt_eq, holdsJ_self hcn hact hf2]; unfold actJ; exact h2w
    · show holdsJ G (15 * c + port G c (sc L c)) (27 * c + f2) = true
      rw [holdsJ_self hcn (by omega) hf2]; exact h2b
  · refine ⟨featX G c (sc L c), ?_, ?_⟩
    · show holdsJ G (15 * c + port G c (sc L c)) (featX G c (sc L c)) = true
      rw [holdsJ_featX G hG hsc hb hms]
      exact Or.inl rfl
    · show holdsJ G (15 * sc L c + port G (sc L c) (pr L (sc L c))) (featX G c (sc L c)) = true
      rw [hps, holdsJ_featX G hG hsc hb hms]
      exact Or.inr (Or.inr (Or.inl rfl))

theorem no_three (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    {g f : ℕ} (hg : g ∈ L) (h1 : holdsJ G (Pp G L g) f = true)
    (h2 : holdsJ G (Wt G L g) f = true) (h3 : holdsJ G (Ps G L g) f = true) : False := by
  obtain ⟨hgn, -, -, ha, hb, hab, -⟩ := cyc_facts hG hdeg hC hg
  obtain ⟨f', hf', rfl, hw⟩ := holdsJ_W hG hdeg hC hg h2
  have e1 : holdsJ G (Pp G L g) (27 * g + f') = locHolds (port G g (pr L g)) f' :=
    holdsJ_self hgn (by omega) hf'
  have e3 : holdsJ G (Ps G L g) (27 * g + f') = locHolds (port G g (sc L g)) f' :=
    holdsJ_self hgn (by omega) hf'
  rw [e1] at h1
  rw [e3] at h3
  unfold actJ at hw
  exact lap_three _ ha _ hb hab f' hf' ⟨h1, hw, h3⟩

/-- No tile meets two different holders of a feature along the first lap. -/
theorem lap_U (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ f X Y Z, (tile (boardJ G) X).testBit f = true → (tile (boardJ G) Y).testBit f = true →
      (tile (boardJ G) Z).testBit f = true → s(X, Y) ∈ lapE G L → s(X, Z) ∈ lapE G L →
      Y = Z := by
  intro f X Y Z hX hY hZ hXY hXZ
  rw [testBit_boardJ] at hX hY hZ
  obtain ⟨g, hg, h1⟩ := lap_nbr hC hXY
  obtain ⟨g', hg', h2⟩ := lap_nbr hC hXZ
  obtain ⟨hgn, -, -, ha, hb, hab, hsn, hpn, -, hgs, hgp, -⟩ := cyc_facts hG hdeg hC hg
  obtain ⟨-, -, -, ha', hb', hab', -⟩ := cyc_facts hG hdeg hC hg'
  obtain ⟨-, -, -, -, hpb, -⟩ := cyc_facts hG hdeg hC hgp
  obtain ⟨-, -, -, hsa, -⟩ := cyc_facts hG hdeg hC hgs
  have hgg : g = g' := by
    rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      simp only [Wt, Pp, Ps, actJ] at h <;> omega
  subst hgg
  have hW : ∀ {Y}, holdsJ G (Wt G L g) f = true → holdsJ G Y f = true → Y / 15 = g := by
    intro Y hw hy
    obtain ⟨f', hf', rfl, -⟩ := holdsJ_W hG hdeg hC hg hw
    obtain ⟨r, hr, rfl, -⟩ := (holdsJ_loc G hgn hf').mp hy
    omega
  rcases h1 with ⟨rfl, hY'⟩ | ⟨rfl, hY'⟩ | ⟨rfl, hY'⟩
  · rcases h2 with ⟨-, hZ'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rcases hY' with rfl | rfl <;> rcases hZ' with rfl | rfl
      · rfl
      · exact (no_three hG hdeg hC hg hY hX hZ).elim
      · exact (no_three hG hdeg hC hg hZ hX hY).elim
      · rfl
    · exfalso; simp only [Wt, Pp, actJ] at h; omega
    · exfalso; simp only [Wt, Ps, actJ] at h; omega
  · rcases h2 with ⟨h, -⟩ | ⟨-, hZ'⟩ | ⟨h, -⟩
    · exfalso; simp only [Wt, Pp, actJ] at h; omega
    · rcases hY' with rfl | rfl <;> rcases hZ' with rfl | rfl
      · rfl
      · exfalso; have := hW hY hZ; simp only [Ps] at this; omega
      · exfalso; have := hW hZ hY; simp only [Ps] at this; omega
      · rfl
    · exfalso; simp only [Pp, Ps] at h; omega
  · rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hZ'⟩
    · exfalso; simp only [Wt, Ps, actJ] at h; omega
    · exfalso; simp only [Pp, Ps] at h; omega
    · rcases hY' with rfl | rfl <;> rcases hZ' with rfl | rfl
      · rfl
      · exfalso; have := hW hY hZ; simp only [Pp] at this; omega
      · exfalso; have := hW hZ hY; simp only [Pp] at this; omega
      · rfl

/-- **The first lap** is a teleport-free play, and it deletes a feature from a tile exactly
when it joins that tile to another holder of the feature. -/
theorem lap_core (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) {c₀ : ℕ} {l : List ℕ}
    (hC : IsCyc G (c₀ :: l)) :
    AllStd (boardJ G) (Pp G (c₀ :: l) c₀) (lapOf (lapSeg G (c₀ :: l)) (c₀ :: l)) ∧
    ∀ X f, (tile (run (boardJ G) (Pp G (c₀ :: l) c₀)
        (lapOf (lapSeg G (c₀ :: l)) (c₀ :: l))) X).testBit f = true ↔
      (tile (boardJ G) X).testBit f = true ∧
        ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G (c₀ :: l) := by
  have hp := lap_pairs hC
  have hE : edges (Pp G (c₀ :: l) c₀) (lapOf (lapSeg G (c₀ :: l)) (c₀ :: l)) =
      lapE G (c₀ :: l) := by
    rw [edges_eq_map_pairs, hp]; rfl
  have := core (b := boardJ G) (x := Pp G (c₀ :: l) c₀)
    (ys := lapOf (lapSeg G (c₀ :: l)) (c₀ :: l))
    (by rw [hE]; exact lap_nodup hG hdeg hC _ hC.nodup (fun c hc => hc))
    (fun e he => lap_ne hG hdeg hC e (by rw [hp] at he; exact he))
    (fun e he => lap_L hG hdeg hC e (by rw [hp] at he; exact he))
    (by rw [hE]; exact lap_U hG hdeg hC)
  rw [hE] at this
  exact this

variable {B : Board}

/-- What the first lap leaves of a gadget: the table `B1loc`. -/
theorem B1_loc (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L)
    {c r f : ℕ} (hc : c ∈ L) (hr : r < 15) (hf : f < 27) :
    (tile B (15 * c + r)).testBit (27 * c + f) = true ↔ B1loc (actJ G L c) r f = true := by
  obtain ⟨hcn, hsc, hpr, ha, hb, hab, hsn, hpn, hne, hcs, hcp, hps, hsp⟩ :=
    cyc_facts hG hdeg hC hc
  have hact : 12 + actJ G L c < 15 := by unfold actJ; omega
  have hnb : (∃ Y, (tile (boardJ G) Y).testBit (27 * c + f) = true ∧
      s(15 * c + r, Y) ∈ lapE G L) ↔
      (((r = port G c (pr L c) ∨ r = port G c (sc L c)) ∧
          locHolds (12 + (port G c (pr L c) + port G c (sc L c) - 1)) f = true) ∨
        (r = 12 + (port G c (pr L c) + port G c (sc L c) - 1) ∧
          (locHolds (port G c (pr L c)) f = true ∨ locHolds (port G c (sc L c)) f = true))) := by
    constructor
    · rintro ⟨Y, hY, hXY⟩
      rw [testBit_boardJ] at hY
      obtain ⟨r', hr', rfl, hl⟩ := (holdsJ_loc G hcn hf).mp hY
      obtain ⟨g, hg, h⟩ := lap_nbr hC hXY
      obtain ⟨-, -, -, ga, gb, gab, gsn, gpn, -, ggs, ggp, -⟩ := cyc_facts hG hdeg hC hg
      obtain ⟨-, -, -, -, gpb, -⟩ := cyc_facts hG hdeg hC ggp
      obtain ⟨-, -, -, gsa, -⟩ := cyc_facts hG hdeg hC ggs
      have hgc : g = c := by
        rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp only [Wt, Pp, Ps, actJ] at hx <;> omega
      subst hgc
      rcases h with ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩ <;>
        simp only [Wt, Pp, Ps, actJ] at hx hy
      · right
        refine ⟨by omega, Or.inl ?_⟩
        rw [show r' = port G g (pr L g) by omega] at hl; exact hl
      · right
        refine ⟨by omega, Or.inr ?_⟩
        rw [show r' = port G g (sc L g) by omega] at hl; exact hl
      · left
        refine ⟨Or.inl (by omega), ?_⟩
        rw [show r' = 12 + (port G g (pr L g) + port G g (sc L g) - 1) by omega] at hl; exact hl
      · exfalso; omega
      · left
        refine ⟨Or.inr (by omega), ?_⟩
        rw [show r' = 12 + (port G g (pr L g) + port G g (sc L g) - 1) by omega] at hl; exact hl
      · exfalso; omega
    · have hWc : (tile (boardJ G) (Wt G L c)).testBit (27 * c + f) =
          locHolds (12 + (port G c (pr L c) + port G c (sc L c) - 1)) f := by
        rw [testBit_boardJ, Wt_eq, holdsJ_self hcn hact hf]; rfl
      rintro (⟨hra | hrb, hw⟩ | ⟨hrw, hpa | hpb⟩)
      · refine ⟨Wt G L c, by rw [hWc]; exact hw, ?_⟩
        rw [show 15 * c + r = Pp G L c by unfold Pp; omega]
        exact (seg_mem hc).1
      · refine ⟨Wt G L c, by rw [hWc]; exact hw, ?_⟩
        rw [show 15 * c + r = Ps G L c by unfold Ps; omega, Sym2.eq_swap]
        exact (seg_mem hc).2.1
      · refine ⟨Pp G L c, ?_, ?_⟩
        · rw [testBit_boardJ]
          show holdsJ G (15 * c + port G c (pr L c)) (27 * c + f) = true
          rw [holdsJ_self hcn (by omega) hf]; exact hpa
        · rw [show 15 * c + r = Wt G L c by unfold Wt actJ; omega, Sym2.eq_swap]
          exact (seg_mem hc).1
      · refine ⟨Ps G L c, ?_, ?_⟩
        · rw [testBit_boardJ]
          show holdsJ G (15 * c + port G c (sc L c)) (27 * c + f) = true
          rw [holdsJ_self hcn (by omega) hf]; exact hpb
        · rw [show 15 * c + r = Wt G L c by unfold Wt actJ; omega]
          exact (seg_mem hc).2.1
  unfold actJ
  rw [lap_B1' _ ha _ hb hab r hr f hf, hB, testBit_boardJ, holdsJ_self hcn hr hf, hnb]

/-- An external link leaves the `P` tile of a cycle edge, and stays on all other tiles. -/
theorem B1_extP (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L)
    {c w : ℕ} (hc : c ∈ L) (hcw : G.adj c w = true) :
    (tile B (15 * c + port G c w)).testBit (featX G c w) = true ↔
      ¬ (w = sc L c ∨ w = pr L c) := by
  obtain ⟨hcn, hsc, hpr, ha, hb, hab, hsn, hpn, hne, hcs, hcp, hps, hsp⟩ :=
    cyc_facts hG hdeg hC hc
  have hk := port_lt_three G hG hdeg hcw
  have hwc : G.adj w c = true := by rw [hG.symm]; exact hcw
  have hm := port_lt_three G hG hdeg hwc
  have hJ : holdsJ G (15 * c + port G c w) (featX G c w) = true :=
    (holdsJ_featX G hG hcw hk hm).mpr (Or.inl rfl)
  rw [hB, testBit_boardJ]
  simp only [hJ, true_and]
  apply not_congr
  constructor
  · rintro ⟨Y, -, hXY⟩
    obtain ⟨g, hg, h⟩ := lap_nbr hC hXY
    obtain ⟨-, gsc, gpr, ga, gb, gab, -⟩ := cyc_facts hG hdeg hC hg
    rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp only [Wt, Pp, Ps, actJ] at hx
    · omega
    · have hgc : g = c := by omega
      subst hgc
      exact Or.inr (port_inj G hcw gpr (by omega))
    · have hgc : g = c := by omega
      subst hgc
      exact Or.inl (port_inj G hcw gsc (by omega))
  · rintro (rfl | rfl)
    · refine ⟨Pp G L (sc L c), ?_, (seg_mem hc).2.2⟩
      rw [testBit_boardJ]
      show holdsJ G (15 * sc L c + port G (sc L c) (pr L (sc L c))) (featX G c (sc L c)) = true
      rw [hps]
      exact (holdsJ_featX G hG hcw hk hm).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · refine ⟨Ps G L (pr L c), ?_, ?_⟩
      · rw [testBit_boardJ]
        show holdsJ G (15 * pr L c + port G (pr L c) (sc L (pr L c))) (featX G c (pr L c)) = true
        rw [hsp]
        exact (holdsJ_featX G hG hcw hk hm).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · have := (seg_mem (G := G) hcp).2.2
        rw [hsp] at this
        rw [Sym2.eq_swap]
        exact this

/-- `Q` tiles keep their external link. -/
theorem B1_extQ (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L)
    {c w : ℕ} (hc : c ∈ L) (hcw : G.adj c w = true) :
    (tile B (15 * c + 3 + port G c w)).testBit (featX G c w) = true := by
  have hk := port_lt_three G hG hdeg hcw
  have hm := port_lt_three G hG hdeg (show G.adj w c = true by rw [hG.symm]; exact hcw)
  rw [hB, testBit_boardJ]
  refine ⟨(holdsJ_featX G hG hcw hk hm).mpr (Or.inr (Or.inl rfl)), ?_⟩
  rintro ⟨Y, -, hXY⟩
  obtain ⟨g, hg, h⟩ := lap_nbr hC hXY
  obtain ⟨-, -, -, ga, gb, gab, -⟩ := cyc_facts hG hdeg hC hg
  rcases h with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ <;> simp only [Wt, Pp, Ps, actJ] at hx <;> omega

end Phase1

/-! ## The rest: an Euler circuit of the remaining plan -/

section Phase2

variable {G : Graph} {L : List ℕ}

/-- The pairs of the plan left after the first lap: inside a gadget, `locH`; between gadgets,
the `Q Q'` pair of each cycle edge. -/
def HJ (G : Graph) (L : List ℕ) (X Y : ℕ) : Prop :=
  (X < 15 * G.n ∧ Y < 15 * G.n ∧ X / 15 = Y / 15 ∧
      locH (actJ G L (X / 15)) (X % 15) (Y % 15) = true) ∨
    ∃ c ∈ L, (X = Qs G L c ∧ Y = Qp G L (sc L c)) ∨ (Y = Qs G L c ∧ X = Qp G L (sc L c))

theorem act_lt (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) {c : ℕ}
    (hc : c ∈ L) : actJ G L c < 3 := by
  obtain ⟨-, -, -, ha, hb, hab, -⟩ := cyc_facts hG hdeg hC hc
  unfold actJ; omega

/-- The pairs of the plan at the tile `15 v + r`. -/
theorem HJ_iff (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    {v r Y : ℕ} (hv : v ∈ L) (hr : r < 15) :
    HJ G L (15 * v + r) Y ↔
      (Y < 15 * G.n ∧ Y / 15 = v ∧ locH (actJ G L v) r (Y % 15) = true) ∨
      (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
      (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v) := by
  obtain ⟨hvn, -, -, ha, hb, -⟩ := cyc_facts hG hdeg hC hv
  have e1 : (15 * v + r) / 15 = v := by omega
  have e2 : (15 * v + r) % 15 = r := by omega
  unfold HJ
  rw [e1, e2]
  constructor
  · rintro (⟨-, hY, hXY, hl⟩ | ⟨c, hc, h | h⟩)
    · exact Or.inl ⟨hY, hXY.symm, hl⟩
    · obtain ⟨-, -, -, ca, cb, -, -, -, -, hcs, -, hps, -⟩ := cyc_facts hG hdeg hC hc
      obtain ⟨hX, hY⟩ := h
      unfold Qs at hX
      have hcv : c = v := by omega
      subst hcv
      refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rw [hY]; unfold Qp; rw [hps]
    · obtain ⟨-, -, -, ca, cb, -, -, -, -, hcs, -, hps, -⟩ := cyc_facts hG hdeg hC hc
      obtain ⟨-, -, -, sa, -⟩ := cyc_facts hG hdeg hC hcs
      obtain ⟨hY, hX⟩ := h
      unfold Qp at hX
      have hcv : sc L c = v := by omega
      have hpc : pr L v = c := by rw [← hcv, hps]
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [hps, hcv] at hX; rw [hpc]; omega
      · rw [hY, ← hpc]; unfold Qs; rw [sc_pr hC.nodup hv]
  · rintro (⟨hY, hYv, hl⟩ | ⟨hr', hY⟩ | ⟨hr', hY⟩)
    · exact Or.inl ⟨by omega, hY, hYv.symm, hl⟩
    · refine Or.inr ⟨v, hv, Or.inl ⟨by unfold Qs; omega, ?_⟩⟩
      rw [hY]; unfold Qp; rw [pr_sc hC.nodup hv]
    · refine Or.inr ⟨pr L v, pr_mem hv, Or.inr ⟨?_, ?_⟩⟩
      · rw [hY]; unfold Qs; rw [sc_pr hC.nodup hv]
      · unfold Qp; rw [sc_pr hC.nodup hv]; omega

theorem decomp {X : ℕ} : ∃ v r, r < 15 ∧ X = 15 * v + r :=
  ⟨X / 15, X % 15, Nat.mod_lt _ (by omega), by omega⟩

theorem HJ_symm (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ X Y, HJ G L X Y → HJ G L Y X := by
  intro X Y h
  rcases h with ⟨hX, hY, hXY, hl⟩ | ⟨c, hc, h | h⟩
  · have hv : X / 15 ∈ L := hC.all _ (by omega)
    refine Or.inl ⟨hY, hX, hXY.symm, ?_⟩
    rw [← hXY, locH_symm _ (act_lt hG hdeg hC hv) _ (Nat.mod_lt _ (by omega)) _
      (Nat.mod_lt _ (by omega))]
    exact hl
  · exact Or.inr ⟨c, hc, Or.inr h⟩
  · exact Or.inr ⟨c, hc, Or.inl h⟩

theorem HJ_irr (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ X, ¬ HJ G L X X := by
  intro X h
  rcases h with ⟨-, -, -, hl⟩ | ⟨c, hc, h | h⟩
  · rw [locH_irr] at hl; exact Bool.false_ne_true hl
  · obtain ⟨-, -, -, -, cb, -, csn, -, -, hcs, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨-, -, -, sa, -⟩ := cyc_facts hG hdeg hC hcs
    obtain ⟨h1, h2⟩ := h
    unfold Qs at h1; unfold Qp at h2; omega
  · obtain ⟨-, -, -, -, cb, -, csn, -, -, hcs, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨-, -, -, sa, -⟩ := cyc_facts hG hdeg hC hcs
    obtain ⟨h1, h2⟩ := h
    unfold Qs at h1; unfold Qp at h2; omega

theorem HJ_lt (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ X Y, HJ G L X Y → X < 15 * G.n ∧ Y < 15 * G.n := by
  intro X Y h
  rcases h with ⟨hX, hY, -⟩ | ⟨c, hc, h | h⟩ <;> try exact ⟨hX, hY⟩
  all_goals
    obtain ⟨hcn, -, -, -, cb, -, -, -, -, hcs, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨hsn, -, -, sa, -⟩ := cyc_facts hG hdeg hC hcs
    obtain ⟨h1, h2⟩ := h
    simp only [Qs, Qp] at h1 h2
    omega

variable {B : Board}

theorem HJ_L (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L) :
    ∀ X Y, HJ G L X Y → ∃ f, (tile B X).testBit f = true ∧ (tile B Y).testBit f = true := by
  intro X Y h
  obtain ⟨v, r, hr, rfl⟩ := decomp (X := X)
  have hXn : 15 * v + r < 15 * G.n := (HJ_lt hG hdeg hC _ _ h).1
  have hv : v ∈ L := hC.all _ (by omega)
  obtain ⟨hvn, hsc, hpr, ha, hb, hab, -, -, -, hvs, hvp, hps, hsp⟩ := cyc_facts hG hdeg hC hv
  rcases (HJ_iff hG hdeg hC hv hr).mp h with ⟨hY, hYv, hl⟩ | ⟨hr', rfl⟩ | ⟨hr', rfl⟩
  · obtain ⟨f, hf, h1, h2⟩ := locH_L _ (act_lt hG hdeg hC hv) _ hr _ (Nat.mod_lt _ (by omega)) hl
    refine ⟨27 * v + f, (B1_loc hG hdeg hC hB hv hr hf).mpr h1, ?_⟩
    have := (B1_loc hG hdeg hC hB hv (Nat.mod_lt Y (by omega)) hf).mpr h2
    rwa [show 15 * v + Y % 15 = Y by omega] at this
  · refine ⟨featX G v (sc L v), ?_, ?_⟩
    · rw [hr']
      have := B1_extQ hG hdeg hC hB hv hsc
      rwa [show 15 * v + 3 + port G v (sc L v) = 15 * v + (3 + port G v (sc L v)) by omega] at this
    · rw [featX_comm]
      exact B1_extQ hG hdeg hC hB hvs (by rw [hG.symm]; exact hsc)
  · refine ⟨featX G v (pr L v), ?_, ?_⟩
    · rw [hr']
      have := B1_extQ hG hdeg hC hB hv hpr
      rwa [show 15 * v + 3 + port G v (pr L v) = 15 * v + (3 + port G v (pr L v)) by omega] at this
    · rw [featX_comm]
      exact B1_extQ hG hdeg hC hB hvp (by rw [hG.symm]; exact hpr)

theorem HJ_E (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L) :
    ∀ f X, (tile B X).testBit f = true → ∃ Y, (tile B Y).testBit f = true ∧ HJ G L X Y := by
  intro f X hXf
  have hJ := ((hB X f).mp hXf).1
  rw [testBit_boardJ, holdsJ_iff] at hJ
  obtain ⟨v, r, hr, rfl⟩ := decomp (X := X)
  have e1 : (15 * v + r) / 15 = v := by omega
  have e2 : (15 * v + r) % 15 = r := by omega
  rw [e1, e2] at hJ
  obtain ⟨hXn, ⟨hfn, hfX, hl⟩ | ⟨hr6, w, hw, hvw, hport, rfl⟩⟩ := hJ
  · have hv : v ∈ L := hC.all _ (by omega)
    obtain ⟨f', hf', rfl⟩ : ∃ f', f' < 27 ∧ f = 27 * v + f' :=
      ⟨f % 27, Nat.mod_lt _ (by omega), by omega⟩
    have h1 := (B1_loc hG hdeg hC hB hv hr hf').mp hXf
    obtain ⟨y, hy, h2, h3⟩ := locH_E _ (act_lt hG hdeg hC hv) _ hf' _ hr h1
    refine ⟨15 * v + y, (B1_loc hG hdeg hC hB hv hy hf').mpr h2, ?_⟩
    exact (HJ_iff hG hdeg hC hv hr).mpr (Or.inl ⟨by omega, by omega, by
      rw [show (15 * v + y) % 15 = y by omega]; exact h3⟩)
  · have hv : v ∈ L := hC.all _ (by omega)
    obtain ⟨hvn, hsc, hpr, ha, hb, hab, -, -, -, hvs, hvp, hps, hsp⟩ := cyc_facts hG hdeg hC hv
    have hk := port_lt_three G hG hdeg hvw
    have hp := act_lt hG hdeg hC hv
    have hwv : G.adj w v = true := by rw [hG.symm]; exact hvw
    by_cases hr3 : r < 3
    · -- a `P` tile: the partner is the `Q` tile of the same port
      have hrk : r = port G v w := by omega
      subst hrk
      refine ⟨15 * v + 3 + port G v w, B1_extQ hG hdeg hC hB hv hvw, ?_⟩
      exact (HJ_iff hG hdeg hC hv hr).mpr (Or.inl ⟨by omega, by omega, by
        rw [show (15 * v + 3 + port G v w) % 15 = 3 + port G v w by omega]
        exact locH_h _ hp _ hk⟩)
    · have hrk : r = 3 + port G v w := by omega
      by_cases hs : w = sc L v
      · subst hs
        refine ⟨15 * sc L v + 3 + port G (sc L v) v, ?_, (HJ_iff hG hdeg hC hv hr).mpr
          (Or.inr (Or.inl ⟨hrk, rfl⟩))⟩
        rw [featX_comm]; exact B1_extQ hG hdeg hC hB hvs hwv
      by_cases hq : w = pr L v
      · subst hq
        refine ⟨15 * pr L v + 3 + port G (pr L v) v, ?_, (HJ_iff hG hdeg hC hv hr).mpr
          (Or.inr (Or.inr ⟨hrk, rfl⟩))⟩
        rw [featX_comm]; exact B1_extQ hG hdeg hC hB hvp hwv
      · refine ⟨15 * v + port G v w, (B1_extP hG hdeg hC hB hv hvw).mpr (by tauto), ?_⟩
        refine (HJ_iff hG hdeg hC hv hr).mpr (Or.inl ⟨by omega, by omega, ?_⟩)
        rw [show (15 * v + port G v w) % 15 = port G v w by omega, hrk,
          locH_symm _ hp _ (by omega) _ (by omega)]
        exact locH_h _ hp _ hk

theorem HJ_U (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    (hB : ∀ X f, (tile B X).testBit f = true ↔ (tile (boardJ G) X).testBit f = true ∧
      ¬ ∃ Y, (tile (boardJ G) Y).testBit f = true ∧ s(X, Y) ∈ lapE G L) :
    ∀ f X Y Z, (tile B X).testBit f = true → (tile B Y).testBit f = true →
      (tile B Z).testBit f = true → HJ G L X Y → HJ G L X Z → Y = Z := by
  intro f X Y Z hXf hYf hZf hXY hXZ
  have hJX := ((hB X f).mp hXf).1
  have hJY := ((hB Y f).mp hYf).1
  have hJZ := ((hB Z f).mp hZf).1
  rw [testBit_boardJ] at hJX hJY hJZ
  have hXYne : X ≠ Y := fun h => HJ_irr hG hdeg hC X (by rw [← h] at hXY; exact hXY)
  have hXZne : X ≠ Z := fun h => HJ_irr hG hdeg hC X (by rw [← h] at hXZ; exact hXZ)
  have hJX' := hJX
  rw [holdsJ_iff] at hJX'
  obtain ⟨v, r, hr, rfl⟩ := decomp (X := X)
  have e1 : (15 * v + r) / 15 = v := by omega
  have e2 : (15 * v + r) % 15 = r := by omega
  rw [e1, e2] at hJX'
  obtain ⟨hXn, ⟨hfn, hfX, hl⟩ | ⟨hr6, w, hw, hvw, hport, rfl⟩⟩ := hJX'
  · have hv : v ∈ L := hC.all _ (by omega)
    have hvn : v < G.n := by omega
    obtain ⟨-, -, -, ha, hb, hab, hsn, hpn, -, hvs, hvp, -⟩ := cyc_facts hG hdeg hC hv
    obtain ⟨f', hf', rfl⟩ : ∃ f', f' < 27 ∧ f = 27 * v + f' :=
      ⟨f % 27, Nat.mod_lt _ (by omega), by omega⟩
    obtain ⟨y, hy, rfl, -⟩ := (holdsJ_loc G hvn hf').mp hJY
    obtain ⟨z, hz, rfl, -⟩ := (holdsJ_loc G hvn hf').mp hJZ
    have hloc : ∀ t, t < 15 → HJ G L (15 * v + r) (15 * v + t) →
        locH (actJ G L v) r t = true := by
      intro t ht h
      rcases (HJ_iff hG hdeg hC hv hr).mp h with ⟨-, -, hl⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · rwa [show (15 * v + t) % 15 = t by omega] at hl
      · exfalso
        have := port_lt_three G hG hdeg
          (show G.adj (sc L v) v = true by
            rw [hG.symm]; exact (cyc_facts hG hdeg hC hv).2.1)
        omega
      · exfalso
        have := port_lt_three G hG hdeg
          (show G.adj (pr L v) v = true by
            rw [hG.symm]; exact (cyc_facts hG hdeg hC hv).2.2.1)
        omega
    have h1 := (B1_loc hG hdeg hC hB hv hr hf').mp hXf
    have h2 := (B1_loc hG hdeg hC hB hv hy hf').mp hYf
    have h3 := (B1_loc hG hdeg hC hB hv hz hf').mp hZf
    rw [locH_U _ (act_lt hG hdeg hC hv) _ hf' _ hr h1 _ hy h2 _ hz h3 (hloc y hy hXY)
      (hloc z hz hXZ)]
  · have hv : v ∈ L := hC.all _ (by omega)
    have hwL : w ∈ L := hC.all _ hw
    obtain ⟨hvn, hsc, hpr, ha, hb, hab, hsn, hpn, -, hvs, hvp, hps, hsp⟩ := cyc_facts hG hdeg hC hv
    have hk := port_lt_three G hG hdeg hvw
    have hwv : G.adj w v = true := by rw [hG.symm]; exact hvw
    have hm := port_lt_three G hG hdeg hwv
    have hvw' : v ≠ w := fun h => by
      have := hG.irrefl v; rw [← h] at hvw; simp [hvw] at this
    have hssv := port_lt_three G hG hdeg (show G.adj (sc L v) v = true by rw [hG.symm]; exact hsc)
    have hppv := port_lt_three G hG hdeg (show G.adj (pr L v) v = true by rw [hG.symm]; exact hpr)
    have hY := (holdsJ_featX G hG hvw hk hm).mp hJY
    have hZ := (holdsJ_featX G hG hvw hk hm).mp hJZ
    by_cases hcyc : w = sc L v ∨ w = pr L v
    · have hPv : (tile B (15 * v + port G v w)).testBit (featX G v w) ≠ true := fun h =>
        (B1_extP hG hdeg hC hB hv hvw).mp h hcyc
      have hcyc' : v = sc L w ∨ v = pr L w := by
        rcases hcyc with h | h
        · right; rw [h, pr_sc hC.nodup hv]
        · left; rw [h, sc_pr hC.nodup hv]
      have hPw : (tile B (15 * w + port G w v)).testBit (featX G v w) ≠ true := by
        rw [featX_comm]; exact fun h => (B1_extP hG hdeg hC hB hwL hwv).mp h hcyc'
      have hX' : r = 3 + port G v w := by
        rcases (show r = port G v w ∨ r = 3 + port G v w by omega) with h | h
        · exfalso; rw [h] at hXf; exact hPv hXf
        · exact h
      have hY' : Y = 15 * v + 3 + port G v w ∨ Y = 15 * w + 3 + port G w v := by
        rcases hY with h | h | h | h
        · exfalso; rw [h] at hYf; exact hPv hYf
        · exact Or.inl h
        · exfalso; rw [h] at hYf; exact hPw hYf
        · exact Or.inr h
      have hZ' : Z = 15 * v + 3 + port G v w ∨ Z = 15 * w + 3 + port G w v := by
        rcases hZ with h | h | h | h
        · exfalso; rw [h] at hZf; exact hPv hZf
        · exact Or.inl h
        · exfalso; rw [h] at hZf; exact hPw hZf
        · exact Or.inr h
      omega
    · -- not a cycle edge: the partners are in the gadget of `v`
      have hgad : ∀ T, HJ G L (15 * v + r) T → T = 15 * w + port G w v ∨
          T = 15 * w + 3 + port G w v → False := by
        intro T hT hTw
        rcases (HJ_iff hG hdeg hC hv hr).mp hT with ⟨-, hTv, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · omega
        · apply hcyc; left
          omega
        · apply hcyc; right
          omega
      rcases hY with h | h | h | h <;> rcases hZ with h' | h' | h' | h' <;>
        first
          | omega
          | exact (hgad _ hXY (Or.inl h)).elim
          | exact (hgad _ hXY (Or.inr h)).elim
          | exact (hgad _ hXZ (Or.inl h')).elim
          | exact (hgad _ hXZ (Or.inr h')).elim

end Phase2

/-! ## Degrees and connectivity of the remaining plan -/

section Phase2b

variable {G : Graph} {L : List ℕ}

/-- **Every tile has even degree** in the remaining plan. -/
theorem HJ_deg (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) {z : ℕ}
    (hz : z < 15 * G.n) : ((Finset.range (15 * G.n)).filter (HJ G L z)).card % 2 = 0 := by
  obtain ⟨v, r, hr, rfl⟩ := decomp (X := z)
  have hv : v ∈ L := hC.all _ (by omega)
  obtain ⟨hvn, hsc, hpr, ha, hb, hab, hsn, hpn, hne, hvs, hvp, hps, hsp⟩ := cyc_facts hG hdeg hC hv
  have hssv := port_lt_three G hG hdeg (show G.adj (sc L v) v = true by rw [hG.symm]; exact hsc)
  have hppv := port_lt_three G hG hdeg (show G.adj (pr L v) v = true by rw [hG.symm]; exact hpr)
  have hsvn : sc L v < G.n := hC.lt _ hvs
  have hpvn : pr L v < G.n := hC.lt _ hvp
  have hp := act_lt hG hdeg hC hv
  have hfil : (Finset.range (15 * G.n)).filter (HJ G L (15 * v + r)) =
      ((Finset.range 15).filter (fun t => locH (actJ G L v) r t = true)).image
        (fun t => 15 * v + t) ∪
      (Finset.range (15 * G.n)).filter (fun Y =>
        (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
        (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v)) := by
    ext Y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      HJ_iff hG hdeg hC hv hr]
    constructor
    · rintro ⟨hY, h | h⟩
      · left; exact ⟨Y % 15, ⟨Nat.mod_lt _ (by omega), h.2.2⟩, by omega⟩
      · right; exact ⟨hY, h⟩
    · rintro (⟨t, ⟨ht, hl⟩, rfl⟩ | ⟨hY, h⟩)
      · refine ⟨by omega, Or.inl ⟨by omega, by omega, ?_⟩⟩
        rw [show (15 * v + t) % 15 = t by omega]; exact hl
      · exact ⟨hY, Or.inr h⟩
  have hdisj : Disjoint (((Finset.range 15).filter (fun t => locH (actJ G L v) r t = true)).image
        (fun t => 15 * v + t))
      ((Finset.range (15 * G.n)).filter (fun Y =>
        (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
        (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v))) := by
    rw [Finset.disjoint_left]
    intro Y h1 h2
    rw [Finset.mem_image] at h1
    rw [Finset.mem_filter] at h2
    obtain ⟨t, ht, rfl⟩ := h1
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rcases h2.2 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hcr : ((Finset.range (15 * G.n)).filter (fun Y =>
        (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
        (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v))).card =
      if r = 3 + port G v (pr L v) ∨ r = 3 + port G v (sc L v) then 1 else 0 := by
    by_cases h1 : r = 3 + port G v (sc L v)
    · have : (Finset.range (15 * G.n)).filter (fun Y =>
          (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
          (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v)) =
          {15 * sc L v + 3 + port G (sc L v) v} := by
        ext Y
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨-, ⟨-, h⟩ | ⟨h', -⟩⟩
          · exact h
          · omega
        · rintro rfl
          exact ⟨by omega, Or.inl ⟨h1, rfl⟩⟩
      rw [this, Finset.card_singleton, if_pos (Or.inr h1)]
    · by_cases h2 : r = 3 + port G v (pr L v)
      · have : (Finset.range (15 * G.n)).filter (fun Y =>
            (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
            (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v)) =
            {15 * pr L v + 3 + port G (pr L v) v} := by
          ext Y
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨-, ⟨h', -⟩ | ⟨-, h⟩⟩
            · omega
            · exact h
          · rintro rfl
            exact ⟨by omega, Or.inr ⟨h2, rfl⟩⟩
        rw [this, Finset.card_singleton, if_pos (Or.inl h2)]
      · have : (Finset.range (15 * G.n)).filter (fun Y =>
            (r = 3 + port G v (sc L v) ∧ Y = 15 * sc L v + 3 + port G (sc L v) v) ∨
            (r = 3 + port G v (pr L v) ∧ Y = 15 * pr L v + 3 + port G (pr L v) v)) = ∅ := by
          ext Y
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
          · exact h1 h
          · exact h2 h
        rw [this, Finset.card_empty, if_neg (by tauto)]
  rw [hfil, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h), hcr]
  have hd := locH_deg _ hp r hr
  obtain ⟨-, hlh⟩ := lohi_of _ ha _ hb hab
  have hif : (if r = 3 + lo (actJ G L v) ∨ r = 3 + hi (actJ G L v) then 1 else 0) =
      (if r = 3 + port G v (pr L v) ∨ r = 3 + port G v (sc L v) then 1 else 0) := by
    unfold actJ
    rcases hlh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega
  rw [hif] at hd
  exact hd

theorem reach_local (p : ℕ) : ∀ k r, r ∈ locReach p k →
    r < 15 ∧ Relation.ReflTransGen (fun a b => a < 15 ∧ b < 15 ∧ locH p a b = true) 0 r := by
  intro k
  induction k with
  | zero =>
    intro r hr
    simp only [locReach, List.mem_singleton] at hr
    subst hr
    exact ⟨by omega, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro r hr
    simp only [locReach, reachStep, List.mem_append, List.mem_filter, List.mem_range,
      List.any_eq_true] at hr
    rcases hr with hr | ⟨hr15, r', hr', hl⟩
    · exact ih r hr
    · obtain ⟨hr'15, hreach⟩ := ih r' hr'
      exact ⟨hr15, hreach.tail ⟨hr'15, hr15, hl⟩⟩

/-- Inside a gadget, every tile is reached. -/
theorem HJ_gadget (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L)
    {v r : ℕ} (hv : v ∈ L) (hr : r < 15) :
    Relation.ReflTransGen (HJ G L) (15 * v) (15 * v + r) := by
  have hp := act_lt hG hdeg hC hv
  have hvn := hC.lt v hv
  obtain ⟨-, h⟩ := reach_local (actJ G L v) 4 r (locH_conn _ hp r hr)
  have key : ∀ t, Relation.ReflTransGen (fun a b => a < 15 ∧ b < 15 ∧
      locH (actJ G L v) a b = true) 0 t →
      Relation.ReflTransGen (HJ G L) (15 * v) (15 * v + t) := by
    intro t ht
    induction ht with
    | refl => rw [Nat.add_zero]
    | @tail b c _ hab ih =>
      obtain ⟨hb15, hc15, hl⟩ := hab
      refine ih.tail ((HJ_iff hG hdeg hC hv hb15).mpr (Or.inl ⟨by omega, by omega, ?_⟩))
      rw [show (15 * v + c) % 15 = c by omega]
      exact hl
  exact key r h

/-- **The remaining plan is connected.** -/
theorem HJ_conn (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ X Y, X < 15 * G.n → Y < 15 * G.n → Relation.ReflTransGen (HJ G L) X Y := by
  have hsymm := HJ_symm hG hdeg hC
  have hbase : ∀ k, k < L.length →
      Relation.ReflTransGen (HJ G L) (15 * L.getD 0 0) (15 * L.getD k 0) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hc : L.getD k 0 ∈ L := getD_mem (by omega)
      obtain ⟨hcn, hsc, -, ha, hb, -, -, -, -, hcs, -, hps, -⟩ := cyc_facts hG hdeg hC hc
      have hm := port_lt_three G hG hdeg
        (show G.adj (sc L (L.getD k 0)) (L.getD k 0) = true by rw [hG.symm]; exact hsc)
      have h1 := HJ_gadget hG hdeg hC hc (r := 3 + port G (L.getD k 0) (sc L (L.getD k 0)))
        (by omega)
      have h2 : HJ G L (15 * L.getD k 0 + (3 + port G (L.getD k 0) (sc L (L.getD k 0))))
          (15 * sc L (L.getD k 0) + (3 + port G (sc L (L.getD k 0)) (L.getD k 0))) :=
        (HJ_iff hG hdeg hC hc (by omega)).mpr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      have h3 := rtg_symm hsymm (HJ_gadget hG hdeg hC hcs
        (r := 3 + port G (sc L (L.getD k 0)) (L.getD k 0)) (by omega))
      rw [← getD_sc hC.nodup hk]
      exact (((ih (by omega)).trans h1).tail h2).trans h3
  have hall : ∀ X, X < 15 * G.n → Relation.ReflTransGen (HJ G L) (15 * L.getD 0 0) X := by
    intro X hX
    obtain ⟨v, r, hr, rfl⟩ := decomp (X := X)
    have hv : v ∈ L := hC.all _ (by omega)
    have := hbase (L.idxOf v) (List.idxOf_lt_length_of_mem hv)
    rw [getD_idxOf hv] at this
    exact this.trans (HJ_gadget hG hdeg hC hv hr)
  intro X Y hX hY
  exact (rtg_symm hsymm (hall X hX)).trans (hall Y hY)

theorem lap_last_lt (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hC : IsCyc G L) :
    ∀ l : List ℕ, (∀ c ∈ l, c ∈ L) → ∀ x, x < 15 * G.n →
      lastTile x (lapOf (lapSeg G L) l) < 15 * G.n
  | [], _, _, hx => hx
  | c :: l, h, x, _ => by
    rw [lapOf, lastTile_append]
    apply lap_last_lt hG hdeg hC l (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hc := h c List.mem_cons_self
    obtain ⟨-, -, -, -, -, -, -, -, -, hcs, -⟩ := cyc_facts hG hdeg hC hc
    obtain ⟨hsn, -, -, sa, -⟩ := cyc_facts hG hdeg hC hcs
    show Pp G L (sc L c) < 15 * G.n
    unfold Pp; omega

end Phase2b

/-! ## Theorem 5 -/

/-- **Theorem 5, "if".** If `G` (simple, maximum degree at most 3) has a Hamiltonian cycle,
then `J(G)` can be cleared without teleports: first lap, then an Euler circuit of the rest. -/
theorem theorem5_if (G : Graph) (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    {v₁ : ℕ} {rest : List ℕ} (hH : HamiltonianCycle G v₁ rest) : Solvable (boardJ G) := by
  have hC := isCyc_of_ham hG hH
  obtain ⟨hstd1, hB⟩ := lap_core hG hdeg hC
  have hlen : (run (boardJ G) (Pp G (v₁ :: rest) v₁)
      (lapOf (lapSeg G (v₁ :: rest)) (v₁ :: rest))).length = 15 * G.n := by
    rw [length_run, length_boardJ]
  have hx₁ : lastTile (Pp G (v₁ :: rest) v₁) (lapOf (lapSeg G (v₁ :: rest)) (v₁ :: rest)) <
      15 * G.n := by
    apply lap_last_lt hG hdeg hC _ (fun c hc => hc)
    obtain ⟨hvn, -, -, ha, -⟩ := cyc_facts hG hdeg hC List.mem_cons_self
    unfold Pp; omega
  obtain ⟨ys, hstd2, hclr⟩ := planned_if
    (b := run (boardJ G) (Pp G (v₁ :: rest) v₁) (lapOf (lapSeg G (v₁ :: rest)) (v₁ :: rest)))
    (HJ G (v₁ :: rest)) (HJ_symm hG hdeg hC) (HJ_irr hG hdeg hC)
    (by rw [hlen]; exact HJ_lt hG hdeg hC)
    (lastTile (Pp G (v₁ :: rest) v₁) (lapOf (lapSeg G (v₁ :: rest)) (v₁ :: rest)))
    (by rw [hlen]; exact fun z hz => HJ_deg hG hdeg hC hz)
    (by rw [hlen]; exact fun X hX => HJ_conn hG hdeg hC _ _ hx₁ hX)
    (HJ_L hG hdeg hC hB) (HJ_U hG hdeg hC hB) (HJ_E hG hdeg hC hB)
  refine ⟨Pp G (v₁ :: rest) v₁, lapOf (lapSeg G (v₁ :: rest)) (v₁ :: rest) ++ ys, _,
    plays_run _ _ _ ((allStd_append _ _ _ _).mpr ⟨hstd1, hstd2⟩), ?_⟩
  rw [run_append]
  exact hclr

/-- **Theorem 5.** For a simple graph `G` with at least two vertices and maximum degree at most
3, `J(G)` can be cleared without teleports if and only if `G` has a Hamiltonian cycle. -/
theorem theorem5 (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) :
    Solvable (boardJ G) ↔ ∃ v₁ rest, HamiltonianCycle G v₁ rest :=
  ⟨theorem5_onlyIf G hG hn hdeg, fun ⟨_, _, hH⟩ => theorem5_if G hG hdeg hH⟩

end TilesProof
