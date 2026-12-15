import TilesProof.Params

/-!
# The construction J(G) of the sharing-2 note, and its parameters

`research/tiles/tiles_sharing2.md`, Section 1. Every vertex `v` gets a gadget of 15 tiles

    P_k = 15v + k,   Q_k = 15v + 3 + k,   Z_k = 15v + 6 + k,   U_p = 15v + 9 + p,   W_p = 15v + 12 + p

with ports `k = 0, 1, 2` and pairs `p = 0, 1, 2` standing for the port pairs `{0,1}, {0,2}, {1,2}`
(the note numbers both from 1). The gadget has 27 features of its own,

    h_k = 27v + k,  z_k = 27v + 3 + k,  z'_k = 27v + 6 + k,
    pu_p = 27v + 9 + p,  up_p = 27v + 12 + p,  qw_p = 27v + 15 + p,  wq_p = 27v + 18 + p,
    al_p = 27v + 21 + p,  be_p = 27v + 24 + p,

placed as in the note, and every edge `vw` of `G` has an external link `x_vw` on `P_k(v)`,
`Q_k(v)`, `P_m(w)`, `Q_m(w)`, where `k` is the port of the edge at `v` and `m` its port at `w`.
The port of `vw` at `v` is the number of neighbours of `v` below `w`.

`theorem4_params`: for a simple graph of maximum degree at most 3, every feature of `J(G)` is
on 0, 2 or 4 tiles, every tile has at most 7 features, two different tiles share at most 2
features and some two share exactly 2 (sharing number 2), and no two tiles are equal.
-/

namespace TilesProof

/-! ## One gadget -/

/-- The lower port of pair `p` (pairs 0, 1, 2 are the port pairs {0,1}, {0,2}, {1,2}). -/
def lo (p : ℕ) : ℕ := if p = 2 then 1 else 0

/-- The upper port of pair `p`. -/
def hi (p : ℕ) : ℕ := if p = 0 then 1 else 2

/-- Local tile `r < 15` of a gadget carries local feature `c < 27`. -/
def locHolds (r c : ℕ) : Bool :=
  if c < 3 then r == c % 3 || r == 3 + c % 3                                    -- h : P, Q
  else if c < 6 then r == c % 3 || r == 6 + c % 3                               -- z : P, Z
  else if c < 9 then r == 3 + c % 3 || r == 6 + c % 3                           -- z' : Q, Z
  else if c < 12 then r == lo (c % 3) || r == 9 + c % 3                         -- pu : P_i, U
  else if c < 15 then r == 9 + c % 3 || r == hi (c % 3)                         -- up : U, P_j
  else if c < 18 then r == 3 + lo (c % 3) || r == 12 + c % 3                    -- qw : Q_i, W
  else if c < 21 then r == 12 + c % 3 || r == 3 + hi (c % 3)                    -- wq : W, Q_j
  else if c < 24 then
    r == lo (c % 3) || r == 9 + c % 3 || r == 12 + c % 3 || r == 3 + hi (c % 3)  -- al
  else if c < 27 then
    r == 9 + c % 3 || r == hi (c % 3) || r == 3 + lo (c % 3) || r == 12 + c % 3  -- be
  else false

/-- The local features of local tile `r`. -/
def locFeats (r : ℕ) : Finset ℕ := (Finset.range 27).filter (fun c => locHolds r c = true)

/-- The local tiles that carry local feature `c`. -/
def locTiles (c : ℕ) : Finset ℕ := (Finset.range 15).filter (fun r => locHolds r c = true)

theorem loc_tiles_card : ∀ c, c < 27 → (locTiles c).card = 2 ∨ (locTiles c).card = 4 := by
  decide +kernel

theorem loc_feats_card : ∀ r, r < 15 → (locFeats r).card ≤ 6 := by decide +kernel

theorem loc_share : ∀ r, r < 15 → ∀ r', r' < 15 → r ≠ r' →
    (locFeats r ∩ locFeats r').card ≤ 2 := by decide +kernel

theorem loc_share6 : ∀ r, r < 6 → ∀ r', r' < 6 → r ≠ r' →
    (locFeats r ∩ locFeats r').card ≤ 1 := by decide +kernel

theorem loc_share_PU : (locFeats 0 ∩ locFeats 9).card = 2 := by decide +kernel

theorem loc_sep : ∀ r, r < 15 → ∀ r', r' < 15 → r ≠ r' →
    ∃ c, c < 27 ∧ locHolds r c ≠ locHolds r' c := by decide +kernel

theorem loc_some : ∀ r, r < 15 → ∃ c, c < 27 ∧ locHolds r c = true := by decide +kernel

/-! ## The board J(G) -/

/-- The port of the edge `vw` at `v`: the number of neighbours of `v` below `w`. -/
def port (G : Graph) (v w : ℕ) : ℕ :=
  ((Finset.range w).filter (fun u => G.adj v u = true)).card

/-- The external link of the edge `vw`. -/
def featX (G : Graph) (v w : ℕ) : ℕ := 24 * G.n + featE G v w

/-- Every feature of `J(G)` is below this bound. -/
def boundJ (G : Graph) : ℕ := 27 * G.n + G.n * G.n

/-- Tile `t` of `J(G)` carries feature `f`. -/
def holdsJ (G : Graph) (t f : ℕ) : Bool :=
  decide (t < 15 * G.n) &&
  ((decide (f < 27 * G.n) && decide (f / 27 = t / 15) && locHolds (t % 15) (f % 27)) ||
   (decide (t % 15 < 6) && (List.range G.n).any (fun w =>
      G.adj (t / 15) w && decide (port G (t / 15) w = t % 15 % 3) &&
        decide (f = featX G (t / 15) w))))

/-- The bitmask of the numbers below `N` that satisfy `p`. -/
def maskBelow (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N + 1 => maskBelow p N ||| (if p N then bit N else 0)

/-- The board `J(G)`: `15 n` tiles. -/
def boardJ (G : Graph) : Board :=
  (List.range (15 * G.n)).map (fun t => maskBelow (holdsJ G t) (boundJ G))

theorem testBit_maskBelow (p : ℕ → Bool) : ∀ (N f : ℕ),
    (maskBelow p N).testBit f = (decide (f < N) && p f)
  | 0, f => by simp [maskBelow]
  | N + 1, f => by
    rw [maskBelow, Nat.testBit_lor, testBit_maskBelow p N f]
    by_cases hf : f = N
    · subst hf
      cases hp : p f <;> simp [hp, testBit_bit]
    · have h1 : (if p N = true then bit N else 0).testBit f = false := by
        split_ifs
        · rw [testBit_bit]; exact decide_eq_false (Ne.symm hf)
        · exact Nat.zero_testBit f
      rw [h1, Bool.or_false]
      by_cases hlt : f < N
      · simp [hlt, show f < N + 1 by omega]
      · simp [hlt, show ¬ f < N + 1 by omega]

theorem length_boardJ (G : Graph) : (boardJ G).length = 15 * G.n := by simp [boardJ]

theorem tile_boardJ (G : Graph) (t : ℕ) :
    tile (boardJ G) t = if t < 15 * G.n then maskBelow (holdsJ G t) (boundJ G) else 0 := by
  split_ifs with ht
  · simp [tile, boardJ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  · exact tile_of_le _ _ (by rw [length_boardJ]; omega)

theorem holdsJ_iff (G : Graph) (t f : ℕ) : holdsJ G t f = true ↔ t < 15 * G.n ∧
    ((f < 27 * G.n ∧ f / 27 = t / 15 ∧ locHolds (t % 15) (f % 27) = true) ∨
     (t % 15 < 6 ∧ ∃ w, w < G.n ∧ G.adj (t / 15) w = true ∧ port G (t / 15) w = t % 15 % 3 ∧
        f = featX G (t / 15) w)) := by
  simp only [holdsJ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, and_assoc]

theorem featX_ge (G : Graph) (v w : ℕ) : 27 * G.n ≤ featX G v w := by
  have := featE_ge G v w; unfold featX; omega

theorem featX_lt (G : Graph) {v w : ℕ} (hv : v < G.n) (hw : w < G.n) :
    featX G v w < boundJ G := by
  have h1 : min v w < G.n := lt_of_le_of_lt (Nat.min_le_left v w) hv
  have h2 : max v w < G.n := max_lt hv hw
  have h3 : G.n * (min v w + 1) ≤ G.n * G.n := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, Nat.mul_one] at h3
  unfold featX featE boundJ
  omega

theorem featX_comm (G : Graph) (v w : ℕ) : featX G v w = featX G w v := by
  unfold featX; rw [featE_comm]

theorem featX_inj (G : Graph) {v w v' w' : ℕ} (hv : v < G.n) (hw : w < G.n) (hv' : v' < G.n)
    (hw' : w' < G.n) (h : featX G v w = featX G v' w') :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') :=
  featE_inj G hv hw hv' hw' (by unfold featX at h; omega)

theorem holdsJ_lt (G : Graph) {t f : ℕ} (h : holdsJ G t f = true) : f < boundJ G := by
  rw [holdsJ_iff] at h
  obtain ⟨ht, ⟨hf, -⟩ | ⟨-, w, hw, -, -, rfl⟩⟩ := h
  · unfold boundJ; omega
  · exact featX_lt G (by omega) hw

theorem holdsJ_tile_lt (G : Graph) {t f : ℕ} (h : holdsJ G t f = true) : t < 15 * G.n :=
  ((holdsJ_iff G t f).mp h).1

/-- **Which features each tile of `J(G)` carries.** -/
theorem testBit_boardJ (G : Graph) (t f : ℕ) :
    (tile (boardJ G) t).testBit f = holdsJ G t f := by
  rw [tile_boardJ]
  split_ifs with ht
  · rw [testBit_maskBelow]
    cases h : holdsJ G t f
    · simp
    · simp [holdsJ_lt G h]
  · have : holdsJ G t f = false := by
      cases h : holdsJ G t f
      · rfl
      · exact absurd (holdsJ_tile_lt G h) ht
    rw [this, Nat.zero_testBit]

/-- A feature of the gadget at `v`. -/
theorem holdsJ_int (G : Graph) {t v c : ℕ} (ht : t < 15 * G.n) (hv : v < G.n) (hc : c < 27) :
    holdsJ G t (27 * v + c) = (decide (t / 15 = v) && locHolds (t % 15) c) := by
  apply Bool.eq_iff_iff.mpr
  rw [holdsJ_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨-, ⟨-, h2, h3⟩ | ⟨-, w, hw, -, -, hx⟩⟩
    · refine ⟨by omega, ?_⟩
      rwa [show (27 * v + c) % 27 = c by omega] at h3
    · exfalso; have := featX_ge G (t / 15) w; omega
  · rintro ⟨h1, h2⟩
    refine ⟨ht, Or.inl ⟨by omega, by omega, ?_⟩⟩
    rwa [show (27 * v + c) % 27 = c by omega]

theorem holdsJ_loc (G : Graph) {v c t : ℕ} (hv : v < G.n) (hc : c < 27) :
    holdsJ G t (27 * v + c) = true ↔ ∃ r, r < 15 ∧ t = 15 * v + r ∧ locHolds r c = true := by
  constructor
  · intro h
    have ht := holdsJ_tile_lt G h
    rw [holdsJ_int G ht hv hc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨t % 15, Nat.mod_lt _ (by omega), by omega, h.2⟩
  · rintro ⟨r, hr, rfl, hl⟩
    rw [holdsJ_int G (by omega) hv hc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show (15 * v + r) % 15 = r by omega]⟩

/-! ## Ports -/

theorem port_strict (G : Graph) {v w w' : ℕ} (hww : w < w') (h : G.adj v w = true) :
    port G v w < port G v w' := by
  unfold port
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  · have : w ∈ (Finset.range w').filter (fun u => G.adj v u = true) := by simp [hww, h]
    rw [← he] at this; simp at this

theorem port_inj (G : Graph) {v w w' : ℕ} (h : G.adj v w = true) (h' : G.adj v w' = true)
    (he : port G v w = port G v w') : w = w' := by
  rcases Nat.lt_trichotomy w w' with hl | rfl | hl
  · exact absurd he (Nat.ne_of_lt (port_strict G hl h))
  · rfl
  · exact absurd he.symm (Nat.ne_of_lt (port_strict G hl h'))

theorem port_lt_deg (G : Graph) {v w : ℕ} (hw : w < G.n) (h : G.adj v w = true) :
    port G v w < deg G v := by
  unfold port deg
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun u hu => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; exact ⟨by omega, hu.2⟩
  · have : w ∈ (Finset.range G.n).filter (fun u => G.adj v u = true) := by simp [hw, h]
    rw [← he] at this; simp at this

/-- **External links.** With maximum degree 3, the link of the edge `uw` is on exactly the
four tiles `P_k(u)`, `Q_k(u)`, `P_m(w)`, `Q_m(w)`. -/
theorem holdsJ_featX (G : Graph) (hG : G.Simple) {u w t : ℕ} (huw : G.adj u w = true)
    (hpu : port G u w < 3) (hpw : port G w u < 3) :
    holdsJ G t (featX G u w) = true ↔
      t = 15 * u + port G u w ∨ t = 15 * u + 3 + port G u w ∨
      t = 15 * w + port G w u ∨ t = 15 * w + 3 + port G w u := by
  obtain ⟨hu, hw⟩ := hG.lt u w huw
  have hwu : G.adj w u = true := by rw [hG.symm]; exact huw
  rw [holdsJ_iff]
  constructor
  · rintro ⟨ht, ⟨hf, -⟩ | ⟨h6, w', hw', -, hp', hx⟩⟩
    · exfalso; have := featX_ge G u w; omega
    · rcases featX_inj G hu hw (by omega) hw' hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h2; rw [← h1] at hp'; omega
      · subst h1; rw [← h2] at hp'; omega
  · rintro (rfl | rfl | rfl | rfl)
    · have e1 : (15 * u + port G u w) / 15 = u := by omega
      have e2 : (15 * u + port G u w) % 15 = port G u w := by omega
      rw [e1, e2]
      exact ⟨by omega, Or.inr ⟨by omega, w, hw, huw, by omega, rfl⟩⟩
    · have e1 : (15 * u + 3 + port G u w) / 15 = u := by omega
      have e2 : (15 * u + 3 + port G u w) % 15 = 3 + port G u w := by omega
      rw [e1, e2]
      exact ⟨by omega, Or.inr ⟨by omega, w, hw, huw, by omega, rfl⟩⟩
    · have e1 : (15 * w + port G w u) / 15 = w := by omega
      have e2 : (15 * w + port G w u) % 15 = port G w u := by omega
      rw [e1, e2]
      exact ⟨by omega, Or.inr ⟨by omega, u, hu, hwu, by omega, featX_comm G u w⟩⟩
    · have e1 : (15 * w + 3 + port G w u) / 15 = w := by omega
      have e2 : (15 * w + 3 + port G w u) % 15 = 3 + port G w u := by omega
      rw [e1, e2]
      exact ⟨by omega, Or.inr ⟨by omega, u, hu, hwu, by omega, featX_comm G u w⟩⟩

/-! ## The features of a tile -/

/-- The features on tile `t` of `J(G)`. -/
def featsJ (G : Graph) (t : ℕ) : Finset ℕ :=
  (Finset.range (boundJ G)).filter (fun f => holdsJ G t f = true)

theorem mem_featsJ (G : Graph) {t f : ℕ} : f ∈ featsJ G t ↔ (tile (boardJ G) t).testBit f = true := by
  unfold featsJ
  rw [Finset.mem_filter, Finset.mem_range, testBit_boardJ]
  exact ⟨fun h => h.2, fun h => ⟨holdsJ_lt G h, h⟩⟩

/-- The external links on tile `t`. -/
def extJ (G : Graph) (t : ℕ) : Finset ℕ :=
  ((Finset.range G.n).filter (fun w => t % 15 < 6 ∧ G.adj (t / 15) w = true ∧
    port G (t / 15) w = t % 15 % 3)).image (featX G (t / 15))

theorem featsJ_eq (G : Graph) {t : ℕ} (ht : t < 15 * G.n) :
    featsJ G t = (locFeats (t % 15)).image (fun c => 27 * (t / 15) + c) ∪ extJ G t := by
  ext f
  rw [mem_featsJ, testBit_boardJ, holdsJ_iff, Finset.mem_union, Finset.mem_image, extJ,
    Finset.mem_image]
  simp only [locFeats, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, ⟨hf, h1, h2⟩ | ⟨h6, w, hw, ha, hp, rfl⟩⟩
    · left; exact ⟨f % 27, ⟨Nat.mod_lt _ (by omega), h2⟩, by omega⟩
    · right; exact ⟨w, ⟨hw, h6, ha, hp⟩, rfl⟩
  · rintro (⟨c, ⟨hc, hl⟩, rfl⟩ | ⟨w, ⟨hw, h6, ha, hp⟩, rfl⟩)
    · refine ⟨ht, Or.inl ⟨by omega, by omega, ?_⟩⟩
      rwa [show (27 * (t / 15) + c) % 27 = c by omega]
    · exact ⟨ht, Or.inr ⟨h6, w, hw, ha, hp, rfl⟩⟩

theorem featsJ_empty (G : Graph) {t : ℕ} (ht : ¬ t < 15 * G.n) : featsJ G t = ∅ := by
  ext f
  rw [mem_featsJ, testBit_boardJ]
  simp only [Finset.notMem_empty, iff_false]
  intro h; exact ht (holdsJ_tile_lt G h)

theorem card_extJ_le (G : Graph) (t : ℕ) : (extJ G t).card ≤ 1 := by
  unfold extJ
  refine le_trans Finset.card_image_le ?_
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  exact port_inj G ha.2.2.1 hb.2.2.1 (ha.2.2.2.trans hb.2.2.2.symm)

theorem extJ_eq_empty (G : Graph) {t : ℕ} (h : 6 ≤ t % 15) : extJ G t = ∅ := by
  unfold extJ
  rw [Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro w _ hw; omega

theorem card_locImage (v : ℕ) (s : Finset ℕ) : (s.image (fun c => 27 * v + c)).card = s.card :=
  Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)

/-- Every tile has at most 7 features. -/
theorem card_featsJ_le (G : Graph) (t : ℕ) : (featsJ G t).card ≤ 7 := by
  by_cases ht : t < 15 * G.n
  · rw [featsJ_eq G ht]
    refine le_trans (Finset.card_union_le _ _) ?_
    rw [card_locImage]
    have h1 := loc_feats_card (t % 15) (Nat.mod_lt _ (by omega))
    have h2 := card_extJ_le G t
    omega
  · rw [featsJ_empty G ht]; simp

/-- **Sharing number at most 2.** -/
theorem card_inter_featsJ_le (G : Graph) {t t' : ℕ} (htt : t ≠ t') :
    (featsJ G t ∩ featsJ G t').card ≤ 2 := by
  by_cases ht : t < 15 * G.n
  · by_cases ht' : t' < 15 * G.n
    · rw [featsJ_eq G ht, featsJ_eq G ht']
      set A := (locFeats (t % 15)).image (fun c => 27 * (t / 15) + c)
      set C := (locFeats (t' % 15)).image (fun c => 27 * (t' / 15) + c)
      have hA : ∀ f ∈ A, f < 27 * G.n := by
        intro f hf
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf
        simp only [locFeats, Finset.mem_filter, Finset.mem_range] at hc; omega
      have hC : ∀ f ∈ C, f < 27 * G.n := by
        intro f hf
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf
        simp only [locFeats, Finset.mem_filter, Finset.mem_range] at hc; omega
      have hB : ∀ f ∈ extJ G t, 27 * G.n ≤ f := by
        intro f hf
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hf
        exact featX_ge G _ w
      have hD : ∀ f ∈ extJ G t', 27 * G.n ≤ f := by
        intro f hf
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hf
        exact featX_ge G _ w
      have hsub : (A ∪ extJ G t) ∩ (C ∪ extJ G t') ⊆ (A ∩ C) ∪ (extJ G t ∩ extJ G t') := by
        intro f hf
        simp only [Finset.mem_inter, Finset.mem_union] at hf ⊢
        obtain ⟨h1 | h1, h2 | h2⟩ := hf
        · exact Or.inl ⟨h1, h2⟩
        · exact absurd (hD f h2) (by have := hA f h1; omega)
        · exact absurd (hC f h2) (by have := hB f h1; omega)
        · exact Or.inr ⟨h1, h2⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
      by_cases hv : t / 15 = t' / 15
      · have hr : t % 15 ≠ t' % 15 := fun h => htt (by omega)
        have hAC : A ∩ C ⊆ (locFeats (t % 15) ∩ locFeats (t' % 15)).image
            (fun c => 27 * (t / 15) + c) := by
          intro f hf
          rw [Finset.mem_inter] at hf
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf.1
          obtain ⟨c', hc', he⟩ := Finset.mem_image.mp hf.2
          have he' : 27 * (t' / 15) + c' = 27 * (t / 15) + c := he
          have hcc : c' = c := by omega
          rw [hcc] at hc'
          exact Finset.mem_image.mpr ⟨c, Finset.mem_inter.mpr ⟨hc, hc'⟩, rfl⟩
        have h1 := le_trans (Finset.card_le_card hAC) (le_of_eq (card_locImage _ _))
        by_cases h6 : t % 15 < 6 ∧ t' % 15 < 6
        · have h2 := loc_share6 (t % 15) h6.1 (t' % 15) h6.2 hr
          have h3 := le_trans (Finset.card_le_card (Finset.inter_subset_left
            (s₁ := extJ G t) (s₂ := extJ G t'))) (card_extJ_le G t)
          omega
        · have h2 := loc_share (t % 15) (Nat.mod_lt _ (by omega)) (t' % 15)
            (Nat.mod_lt _ (by omega)) hr
          have h3 : extJ G t ∩ extJ G t' = ∅ := by
            rcases not_and_or.mp h6 with h | h
            · rw [extJ_eq_empty G (by omega), Finset.empty_inter]
            · rw [extJ_eq_empty G (t := t') (by omega), Finset.inter_empty]
          rw [h3, Finset.card_empty]
          omega
      · have hAC : A ∩ C = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro f hf
          rw [Finset.mem_inter] at hf
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hf.1
          obtain ⟨c', hc', he⟩ := Finset.mem_image.mp hf.2
          simp only [locFeats, Finset.mem_filter, Finset.mem_range] at hc hc'
          omega
        rw [hAC, Finset.card_empty]
        have h3 := le_trans (Finset.card_le_card (Finset.inter_subset_left
            (s₁ := extJ G t) (s₂ := extJ G t'))) (card_extJ_le G t)
        omega
    · rw [featsJ_empty G ht', Finset.inter_empty]; simp
  · rw [featsJ_empty G ht, Finset.empty_inter]; simp

/-- Some two tiles share exactly 2 features: `P_0` and `U_0` of vertex 0 share `pu_0`, `al_0`. -/
theorem card_inter_featsJ_PU (G : Graph) (hn : 1 ≤ G.n) :
    (featsJ G 0 ∩ featsJ G 9).card = 2 := by
  have hsub : featsJ G 0 ∩ featsJ G 9 = locFeats 0 ∩ locFeats 9 := by
    ext f
    rw [Finset.mem_inter, Finset.mem_inter, mem_featsJ, mem_featsJ, testBit_boardJ,
      testBit_boardJ]
    simp only [locFeats, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h0, h9⟩
      have hf : f < 27 := by
        rw [holdsJ_iff] at h9
        obtain ⟨-, ⟨-, h1, -⟩ | ⟨h6, -⟩⟩ := h9
        · omega
        · omega
      have e := holdsJ_int G (t := 0) (v := 0) (c := f) (by omega) (by omega) hf
      have e' := holdsJ_int G (t := 9) (v := 0) (c := f) (by omega) (by omega) hf
      simp only [Nat.mul_zero, Nat.zero_add] at e e'
      rw [e] at h0
      rw [e'] at h9
      simp at h0 h9
      exact ⟨⟨hf, h0⟩, ⟨hf, h9⟩⟩
    · rintro ⟨⟨hf, h0⟩, ⟨-, h9⟩⟩
      have e := holdsJ_int G (t := 0) (v := 0) (c := f) (by omega) (by omega) hf
      have e' := holdsJ_int G (t := 9) (v := 0) (c := f) (by omega) (by omega) hf
      simp only [Nat.mul_zero, Nat.zero_add] at e e'
      rw [e, e']
      simp [h0, h9]
  rw [hsub]
  exact loc_share_PU

/-! ## How many tiles carry each feature -/

theorem holders_boardJ_eq (G : Graph) {f : ℕ} {S : Finset ℕ}
    (h : ∀ t, holdsJ G t f = true ↔ t ∈ S) : holders (boardJ G) f = S.card := by
  unfold holders
  congr 1
  ext t
  rw [Finset.mem_filter, Finset.mem_range, length_boardJ, testBit_boardJ, h]
  constructor
  · exact fun h => h.2
  · intro hS
    exact ⟨holdsJ_tile_lt G ((h t).mpr hS), hS⟩

theorem port_lt_three (G : Graph) (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    {v w : ℕ} (h : G.adj v w = true) : port G v w < 3 := by
  obtain ⟨hv, hw⟩ := hG.lt v w h
  have := port_lt_deg G hw h
  have := hdeg v hv
  omega

/-- **Every feature of `J(G)` is on 0, 2 or 4 tiles.** -/
theorem holders_boardJ (G : Graph) (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (f : ℕ) : holders (boardJ G) f = 0 ∨ holders (boardJ G) f = 2 ∨ holders (boardJ G) f = 4 := by
  by_cases h : ∃ t, holdsJ G t f = true
  · obtain ⟨t, ht⟩ := h
    have ht' := (holdsJ_iff G t f).mp ht
    obtain ⟨htn, ⟨hf, -, -⟩ | ⟨-, w, hw, ha, -, rfl⟩⟩ := ht'
    · obtain ⟨v, c, hc, rfl⟩ : ∃ v c, c < 27 ∧ f = 27 * v + c :=
        ⟨f / 27, f % 27, Nat.mod_lt _ (by omega), by omega⟩
      have hv : v < G.n := by omega
      rw [holders_boardJ_eq G (S := (locTiles c).image (fun r => 15 * v + r))]
      · rw [Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)]
        rcases loc_tiles_card c hc with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · intro t
        rw [holdsJ_loc G hv hc, Finset.mem_image]
        simp only [locTiles, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨r, hr, rfl, hl⟩; exact ⟨r, ⟨hr, hl⟩, rfl⟩
        · rintro ⟨r, ⟨hr, hl⟩, rfl⟩; exact ⟨r, hr, rfl, hl⟩
    · set u := t / 15
      have hne : u ≠ w := fun h => by rw [h, hG.irrefl] at ha; exact Bool.false_ne_true ha
      have hwu : G.adj w u = true := by rw [hG.symm]; exact ha
      have hpu := port_lt_three G hG hdeg ha
      have hpw := port_lt_three G hG hdeg hwu
      right; right
      rw [holders_boardJ_eq G (S := {15 * u + port G u w, 15 * u + 3 + port G u w,
        15 * w + port G w u, 15 * w + 3 + port G w u})
        (fun z => by rw [holdsJ_featX G hG ha hpu hpw]; simp)]
      have h1 : 15 * u + port G u w ∉ ({15 * u + 3 + port G u w, 15 * w + port G w u,
          15 * w + 3 + port G w u} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h2 : 15 * u + 3 + port G u w ∉ ({15 * w + port G w u,
          15 * w + 3 + port G w u} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_pair (by omega)]
  · left
    unfold holders
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    rw [testBit_boardJ] at ht
    exact h ⟨t, ht⟩

/-- No two tiles of `J(G)` are equal. -/
theorem tileJ_ne (G : Graph) {t t' : ℕ} (ht : t < 15 * G.n) (ht' : t' < 15 * G.n)
    (h : t ≠ t') : tile (boardJ G) t ≠ tile (boardJ G) t' := by
  intro heq
  have key : ∀ f, holdsJ G t f = holdsJ G t' f := fun f => by
    rw [← testBit_boardJ, ← testBit_boardJ, heq]
  have hv : t / 15 < G.n := by omega
  by_cases hvv : t / 15 = t' / 15
  · obtain ⟨c, hc, hne⟩ := loc_sep (t % 15) (Nat.mod_lt _ (by omega)) (t' % 15)
      (Nat.mod_lt _ (by omega)) (fun e => h (by omega))
    have := key (27 * (t / 15) + c)
    rw [holdsJ_int G ht hv hc, holdsJ_int G ht' hv hc, ← hvv] at this
    simp only [decide_true, Bool.true_and] at this
    exact hne this
  · obtain ⟨c, hc, hl⟩ := loc_some (t % 15) (Nat.mod_lt _ (by omega))
    have := key (27 * (t / 15) + c)
    rw [holdsJ_int G ht hv hc, holdsJ_int G ht' hv hc] at this
    simp only [decide_true, Bool.true_and, hl] at this
    rw [eq_comm, Bool.and_eq_true, decide_eq_true_eq] at this
    exact hvv this.1.symm

/-- **The parameters of Theorem 4.** For a simple graph `G` with at least one vertex and
maximum degree at most 3: every feature of `J(G)` is on 0, 2 or 4 tiles; every tile has at
most 7 features; two different tiles share at most 2 features, and some two share exactly 2
(sharing number 2); no two tiles are equal. -/
theorem theorem4_params (G : Graph) (hG : G.Simple) (hn : 1 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) :
    (∀ f, holders (boardJ G) f = 0 ∨ holders (boardJ G) f = 2 ∨ holders (boardJ G) f = 4) ∧
    (∀ t, (featsJ G t).card ≤ 7) ∧
    (∀ t t', t ≠ t' → (featsJ G t ∩ featsJ G t').card ≤ 2) ∧
    (∃ t t', t ≠ t' ∧ (featsJ G t ∩ featsJ G t').card = 2) ∧
    (∀ t t', t < 15 * G.n → t' < 15 * G.n → t ≠ t' → tile (boardJ G) t ≠ tile (boardJ G) t') :=
  ⟨holders_boardJ G hG hdeg, card_featsJ_le G, fun _ _ h => card_inter_featsJ_le G h,
    ⟨0, 9, by omega, card_inter_featsJ_PU G hn⟩, fun _ _ ht ht' h => tileJ_ne G ht ht' h⟩

end TilesProof
