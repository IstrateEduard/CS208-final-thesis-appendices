import TilesProof.Euler

/-!
# The parameters of Theorem 1

`research/tiles/tiles_np_complete.md`, Theorem 1 and Section 5. For a simple graph `G`:

* `holders_boardI`: every feature of `I(G)` is on exactly 2 or exactly 4 tiles;
* `card_feats_tA`, `card_feats_tB`, `card_feats_tC`: `A_v` and `B_v` have `2 + deg(v)`
  features, `C_v` has 2;
* `card_inter_AB`, `card_inter_le`: `A_v` and `B_v` share `1 + deg(v)` features, and two
  different tiles share at most `1 + Δ` features when every degree is at most `Δ`;
* `tile_ne`: no two tiles of `I(G)` are equal.

`theorem1_params` collects them for cubic graphs: every feature on 2 or 4 tiles, every tile
with 2 or 5 features, sharing number exactly 4, no two tiles equal.
-/

namespace TilesProof

open Classical

/-- Every feature of `I(G)` is below this bound (`boardI_size`). -/
def featBound (G : Graph) : ℕ := 3 * G.n + G.n * G.n

/-- The features on tile `t` of `I(G)`. -/
def feats (G : Graph) (t : ℕ) : Finset ℕ :=
  (Finset.range (featBound G)).filter (fun f => (tile (boardI G) t).testBit f = true)

/-- The degree of `v` in `G`. -/
def deg (G : Graph) (v : ℕ) : ℕ := ((Finset.range G.n).filter (fun w => G.adj v w = true)).card

theorem mem_feats (G : Graph) {t f : ℕ} :
    f ∈ feats G t ↔ (tile (boardI G) t).testBit f = true := by
  unfold feats
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hf
    have hlt := (boardI_size G).2 t
    have hle : 2 ^ (3 * G.n + G.n * G.n) ≤ 2 ^ f :=
      Nat.pow_le_pow_right (by omega) (by unfold featBound at hf; omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hle)] at h
    exact Bool.false_ne_true h

theorem feats_eq_empty (G : Graph) {t : ℕ} (ht : 3 * G.n ≤ t) : feats G t = ∅ := by
  ext f
  rw [mem_feats, tile_of_le _ _ (by rw [length_boardI]; exact ht), Nat.zero_testBit]
  simp

theorem tile_tA (G : Graph) {v : ℕ} (hv : v < G.n) : tile (boardI G) (tA v) = tileA G v := by
  have h1 : tA v / 3 = v := by unfold tA; omega
  rw [tile_boardI, if_pos (show tA v < 3 * G.n by unfold tA; omega), tileI,
    if_pos (show tA v % 3 = 0 by unfold tA; omega), h1]

theorem tile_tB (G : Graph) {v : ℕ} (hv : v < G.n) : tile (boardI G) (tB v) = tileB G v := by
  have h1 : tB v / 3 = v := by unfold tB; omega
  rw [tile_boardI, if_pos (show tB v < 3 * G.n by unfold tB; omega), tileI,
    if_neg (show ¬ tB v % 3 = 0 by unfold tB; omega),
    if_pos (show tB v % 3 = 1 by unfold tB; omega), h1]

theorem tile_tC (G : Graph) {v : ℕ} (hv : v < G.n) : tile (boardI G) (tC v) = tileC v := by
  have h1 : tC v / 3 = v := by unfold tC; omega
  rw [tile_boardI, if_pos (show tC v < 3 * G.n by unfold tC; omega), tileI,
    if_neg (show ¬ tC v % 3 = 0 by unfold tC; omega),
    if_neg (show ¬ tC v % 3 = 1 by unfold tC; omega), h1]

/-! ## The features of each tile -/

/-- The edge features at `v`. -/
def edgeFeats (G : Graph) (v : ℕ) : Finset ℕ :=
  ((Finset.range G.n).filter (fun w => G.adj v w = true)).image (featE G v)

theorem card_edgeFeats (G : Graph) {v : ℕ} (hv : v < G.n) : (edgeFeats G v).card = deg G v := by
  unfold edgeFeats deg
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
  rcases featE_inj G hv ha.1 hv hb.1 hab with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · omega

theorem mem_edgeFeats (G : Graph) {v f : ℕ} :
    f ∈ edgeFeats G v ↔ ∃ w, w < G.n ∧ G.adj v w = true ∧ featE G v w = f := by
  unfold edgeFeats
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

theorem featE_ge' (G : Graph) {v f : ℕ} (h : f ∈ edgeFeats G v) : 3 * G.n ≤ f := by
  obtain ⟨w, -, -, rfl⟩ := (mem_edgeFeats G).mp h
  exact featE_ge G v w

theorem feats_tA (G : Graph) {v : ℕ} (hv : v < G.n) :
    feats G (tA v) = insert (featA v) (insert (featC v) (edgeFeats G v)) := by
  ext f
  rw [mem_feats, tile_tA G hv, testBit_tileA, Finset.mem_insert, Finset.mem_insert,
    mem_edgeFeats, eq_comm (a := f), eq_comm (a := f)]

theorem feats_tB (G : Graph) {v : ℕ} (hv : v < G.n) :
    feats G (tB v) = insert (featA v) (insert (featD v) (edgeFeats G v)) := by
  ext f
  rw [mem_feats, tile_tB G hv, testBit_tileB, Finset.mem_insert, Finset.mem_insert,
    mem_edgeFeats, eq_comm (a := f), eq_comm (a := f)]

theorem feats_tC (G : Graph) {v : ℕ} (hv : v < G.n) : feats G (tC v) = {featC v, featD v} := by
  ext f
  rw [mem_feats, tile_tC G hv, testBit_tileC, Finset.mem_insert, Finset.mem_singleton,
    eq_comm (a := f), eq_comm (a := f)]

theorem card_feats_tA (G : Graph) {v : ℕ} (hv : v < G.n) :
    (feats G (tA v)).card = 2 + deg G v := by
  have hA : featA v ∉ insert (featC v) (edgeFeats G v) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · unfold featA featC at h; omega
    · have := featE_ge' G h; unfold featA at this; omega
  have hC : featC v ∉ edgeFeats G v := fun h => by
    have := featE_ge' G h; unfold featC at this; omega
  rw [feats_tA G hv, Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hC,
    card_edgeFeats G hv]
  omega

theorem card_feats_tB (G : Graph) {v : ℕ} (hv : v < G.n) :
    (feats G (tB v)).card = 2 + deg G v := by
  have hA : featA v ∉ insert (featD v) (edgeFeats G v) := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · unfold featA featD at h; omega
    · have := featE_ge' G h; unfold featA at this; omega
  have hD : featD v ∉ edgeFeats G v := fun h => by
    have := featE_ge' G h; unfold featD at this; omega
  rw [feats_tB G hv, Finset.card_insert_of_notMem hA, Finset.card_insert_of_notMem hD,
    card_edgeFeats G hv]
  omega

theorem card_feats_tC (G : Graph) {v : ℕ} (hv : v < G.n) : (feats G (tC v)).card = 2 := by
  rw [feats_tC G hv, Finset.card_pair (by unfold featC featD; omega)]

/-! ## Every feature is on 2 or 4 tiles -/

theorem holders_eq (G : Graph) {f : ℕ} {S : Finset ℕ}
    (hS : ∀ z, (tile (boardI G) z).testBit f = true ↔ z ∈ S) :
    holders (boardI G) f = S.card := by
  unfold holders
  congr 1
  ext z
  rw [Finset.mem_filter, Finset.mem_range, hS]
  constructor
  · exact fun h => h.2
  · intro hz
    exact ⟨lt_length_of_testBit ((hS z).mpr hz), hz⟩

/-- **Every feature of `I(G)` is on exactly 2 or exactly 4 tiles** (0 for numbers that are not
features). -/
theorem holders_boardI (G : Graph) (hG : G.Simple) (f : ℕ) :
    holders (boardI G) f = 0 ∨ holders (boardI G) f = 2 ∨ holders (boardI G) f = 4 := by
  by_cases h : ∃ t, (tile (boardI G) t).testBit f = true
  · obtain ⟨t, ht⟩ := h
    obtain ⟨htn, hc⟩ := feat_cases G ht
    have hv : t / 3 < G.n := by omega
    rcases hc with ⟨hf, hf3⟩ | ⟨w, hw, ha, rfl⟩
    · right; left
      have hr : f % 3 = 0 ∨ f % 3 = 1 ∨ f % 3 = 2 := by omega
      rcases hr with hr | hr | hr
      · have hf' : f = featA (t / 3) := by unfold featA; omega
        rw [hf', holders_eq G (f := featA (t / 3)) (S := {tA (t / 3), tB (t / 3)})
          (fun z => by rw [has_featA G hv]; simp)]
        exact Finset.card_pair (by unfold tA tB; omega)
      · have hf' : f = featC (t / 3) := by unfold featC; omega
        rw [hf', holders_eq G (f := featC (t / 3)) (S := {tA (t / 3), tC (t / 3)})
          (fun z => by rw [has_featC G hv]; simp)]
        exact Finset.card_pair (by unfold tA tC; omega)
      · have hf' : f = featD (t / 3) := by unfold featD; omega
        rw [hf', holders_eq G (f := featD (t / 3)) (S := {tB (t / 3), tC (t / 3)})
          (fun z => by rw [has_featD G hv]; simp)]
        exact Finset.card_pair (by unfold tB tC; omega)
    · right; right
      have hne : t / 3 ≠ w := fun h => by
        rw [← h, hG.irrefl] at ha; exact Bool.false_ne_true ha
      rw [holders_eq G (f := featE G (t / 3) w)
        (S := {tA (t / 3), tB (t / 3), tA w, tB w}) (fun z => by rw [has_featE G hG ha]; simp)]
      have h1 : tA (t / 3) ∉ ({tB (t / 3), tA w, tB w} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; unfold tA tB; omega
      have h2 : tB (t / 3) ∉ ({tA w, tB w} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; unfold tA tB; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_pair (by unfold tA tB; omega)]
  · left
    unfold holders
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    exact h ⟨z, hz⟩

/-! ## Features shared by two tiles -/

theorem inter_AB (G : Graph) {v : ℕ} (hv : v < G.n) :
    feats G (tA v) ∩ feats G (tB v) = insert (featA v) (edgeFeats G v) := by
  rw [feats_tA G hv, feats_tB G hv]
  ext f
  simp only [Finset.mem_inter, Finset.mem_insert]
  constructor
  · rintro ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;>
      first
      | exact Or.inl h1
      | exact Or.inr h1
      | exact Or.inl h2
      | exact Or.inr h2
      | (exfalso; rw [h1] at h2; unfold featC featD at h2; omega)
  · rintro (h | h)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr (Or.inr h), Or.inr (Or.inr h)⟩

/-- `A_v` and `B_v` share `a_v` and the edge features at `v`: `1 + deg(v)` features. -/
theorem card_inter_AB (G : Graph) {v : ℕ} (hv : v < G.n) :
    (feats G (tA v) ∩ feats G (tB v)).card = 1 + deg G v := by
  have hA : featA v ∉ edgeFeats G v := fun h => by
    have := featE_ge' G h; unfold featA at this; omega
  rw [inter_AB G hv, Finset.card_insert_of_notMem hA, card_edgeFeats G hv]
  omega

theorem card_le_one_of_forall {S : Finset ℕ} {a : ℕ} (h : ∀ f ∈ S, f = a) : S.card ≤ 1 := by
  calc S.card ≤ ({a} : Finset ℕ).card :=
        Finset.card_le_card (fun f hf => Finset.mem_singleton.mpr (h f hf))
    _ = 1 := Finset.card_singleton a

theorem card_inter_AC (G : Graph) {v : ℕ} (hv : v < G.n) :
    (feats G (tA v) ∩ feats G (tC v)).card ≤ 1 := by
  apply card_le_one_of_forall (a := featC v)
  intro f hf
  rw [Finset.mem_inter, feats_tC G hv, Finset.mem_insert, Finset.mem_singleton] at hf
  obtain ⟨hA, h | h⟩ := hf
  · exact h
  · rw [h, mem_feats, has_featD G hv] at hA
    unfold tA tB tC at hA; omega

theorem card_inter_BC (G : Graph) {v : ℕ} (hv : v < G.n) :
    (feats G (tB v) ∩ feats G (tC v)).card ≤ 1 := by
  apply card_le_one_of_forall (a := featD v)
  intro f hf
  rw [Finset.mem_inter, feats_tC G hv, Finset.mem_insert, Finset.mem_singleton] at hf
  obtain ⟨hB, h | h⟩ := hf
  · rw [h, mem_feats, has_featC G hv] at hB
    unfold tA tB tC at hB; omega
  · exact h

/-- Tiles of two different vertices share at most one feature. -/
theorem card_inter_cross (G : Graph) (hG : G.Simple) {i j : ℕ} (hij : i / 3 ≠ j / 3) :
    (feats G i ∩ feats G j).card ≤ 1 := by
  apply card_le_one_of_forall (a := featE G (i / 3) (j / 3))
  intro f hf
  rw [Finset.mem_inter, mem_feats, mem_feats] at hf
  exact (cross_share G hG hij hf.1 hf.2).1

/-- **Sharing number.** Two different tiles of `I(G)` share at most `1 + Δ` features when every
degree is at most `Δ`. -/
theorem card_inter_le (G : Graph) (hG : G.Simple) {D : ℕ}
    (hD : ∀ v, v < G.n → deg G v ≤ D) {i j : ℕ} (hij : i ≠ j) :
    (feats G i ∩ feats G j).card ≤ 1 + D := by
  by_cases hi : i < 3 * G.n
  · by_cases hj : j < 3 * G.n
    · by_cases hv : i / 3 = j / 3
      · have hvn : i / 3 < G.n := by omega
        have hci : i = tA (i / 3) ∨ i = tB (i / 3) ∨ i = tC (i / 3) := by unfold tA tB tC; omega
        have hcj : j = tA (i / 3) ∨ j = tB (i / 3) ∨ j = tC (i / 3) := by unfold tA tB tC; omega
        have hAB := card_inter_AB G hvn
        have hAC := card_inter_AC G hvn
        have hBC := card_inter_BC G hvn
        have hd := hD _ hvn
        rcases hci with h1 | h1 | h1 <;> rcases hcj with h2 | h2 | h2 <;>
          first
          | exact absurd (h1.trans h2.symm) hij
          | (rw [h1, h2]; omega)
          | (rw [h1, h2, Finset.inter_comm]; omega)
      · have := card_inter_cross G hG hv; omega
    · rw [feats_eq_empty G (t := j) (by omega), Finset.inter_empty]; simp
  · rw [feats_eq_empty G (t := i) (by omega), Finset.empty_inter]; simp

/-! ## No two tiles are equal -/

/-- **No two tiles of `I(G)` are equal.** -/
theorem tile_ne (G : Graph) {i j : ℕ} (hi : i < 3 * G.n) (hij : i ≠ j) :
    tile (boardI G) i ≠ tile (boardI G) j := by
  intro heq
  have hv : i / 3 < G.n := by omega
  have key : ∀ f, (tile (boardI G) i).testBit f = true → (tile (boardI G) j).testBit f = true :=
    fun f h => by rw [← heq]; exact h
  have eA : tA (i / 3) = 3 * (i / 3) := rfl
  have eB : tB (i / 3) = 3 * (i / 3) + 1 := rfl
  have eC : tC (i / 3) = 3 * (i / 3) + 2 := rfl
  have hci : i = tA (i / 3) ∨ i = tB (i / 3) ∨ i = tC (i / 3) := by omega
  rcases hci with h | h | h
  · -- `A_v` has `a_v` and `c_v`; only `B_v` also has `a_v`, only `C_v` also has `c_v`
    have hA := (has_featA G hv).mp (key _ ((has_featA G hv).mpr (Or.inl h)))
    have hC := (has_featC G hv).mp (key _ ((has_featC G hv).mpr (Or.inl h)))
    omega
  · have hA := (has_featA G hv).mp (key _ ((has_featA G hv).mpr (Or.inr h)))
    have hD := (has_featD G hv).mp (key _ ((has_featD G hv).mpr (Or.inl h)))
    omega
  · have hC := (has_featC G hv).mp (key _ ((has_featC G hv).mpr (Or.inr h)))
    have hD := (has_featD G hv).mp (key _ ((has_featD G hv).mpr (Or.inr h)))
    omega

/-! ## Theorem 1's list -/

/-- **The parameters of Theorem 1.** For a simple cubic graph `G` with at least one vertex,
in `I(G)`: every feature is on exactly 2 or exactly 4 tiles, every tile has 2 or 5 features,
any two different tiles share at most 4 features and some two share exactly 4 (sharing number
4), and no two tiles are equal. -/
theorem theorem1_params (G : Graph) (hG : G.Simple) (hn : 1 ≤ G.n)
    (hcubic : ∀ v, v < G.n → deg G v = 3) :
    (∀ f, holders (boardI G) f ≠ 0 → holders (boardI G) f = 2 ∨ holders (boardI G) f = 4) ∧
    (∀ t, t < 3 * G.n → (feats G t).card = 2 ∨ (feats G t).card = 5) ∧
    (∀ i j, i ≠ j → (feats G i ∩ feats G j).card ≤ 4) ∧
    (∃ i j, i ≠ j ∧ (feats G i ∩ feats G j).card = 4) ∧
    (∀ i j, i < 3 * G.n → i ≠ j → tile (boardI G) i ≠ tile (boardI G) j) := by
  refine ⟨fun f hf => ?_, fun t ht => ?_, fun i j hij => ?_, ⟨tA 0, tB 0, ?_, ?_⟩,
    fun i j hi hij => tile_ne G hi hij⟩
  · rcases holders_boardI G hG f with h | h | h
    · exact absurd h hf
    · exact Or.inl h
    · exact Or.inr h
  · have hv : t / 3 < G.n := by omega
    have hct : t = tA (t / 3) ∨ t = tB (t / 3) ∨ t = tC (t / 3) := by unfold tA tB tC; omega
    rcases hct with h | h | h <;> rw [h]
    · rw [card_feats_tA G hv, hcubic _ hv]; right; rfl
    · rw [card_feats_tB G hv, hcubic _ hv]; right; rfl
    · left; exact card_feats_tC G hv
  · exact card_inter_le G hG (D := 3) (fun v hv => (hcubic v hv).le) hij
  · unfold tA tB; omega
  · rw [card_inter_AB G hn, hcubic 0 hn]

end TilesProof
