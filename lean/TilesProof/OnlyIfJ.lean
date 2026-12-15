import TilesProof.BoardJ

/-!
# Theorem 5, "only if": a solution of J(G) gives a Hamiltonian cycle

`research/tiles/tiles_sharing2.md`, Sections 2 and 3: Lemma 1 (degrees in the graph of used
pairs), Lemma 2 (`s_v` is even), and the proof of "only if".

The partner structure inside one gadget is a finite table (`locPartner`): a private feature has
one possible pair, and each internal link is in one of three states. Lemma 1, summed over the
P/U side and over the Q/W side of a gadget, is checked by Lean's kernel over all `3^6` states
of the six internal links (`locDeg_sumP`, `locDeg_sumQ`). The rest of the proof connects that
table to an actual solution.
-/

namespace TilesProof

/-! ## The partners inside one gadget, as a finite table -/

/-- The partner of `r` for a feature on the two tiles `a`, `b`. -/
def pairPartner (a b r : ℕ) : ℕ := if r = a then b else a

/-- The partner of `r` for a link on the four tiles `a, b, c, d`, in state `s`:
0 pairs `ab, cd` (the link rides), 1 pairs `ac, bd`, 2 pairs `ad, bc`. -/
def quadPartner (a b c d s r : ℕ) : ℕ :=
  if r = a then (if s = 0 then b else if s = 1 then c else d)
  else if r = b then (if s = 0 then a else if s = 1 then d else c)
  else if r = c then (if s = 0 then d else if s = 1 then a else b)
  else (if s = 0 then c else if s = 1 then b else a)

/-- The local partner of local tile `r` for local feature `c`, when `al_p` is in state `A p`
and `be_p` in state `B p`. For both links the four tiles are listed as (P-tile, `U_p`, `W_p`,
Q-tile), so state 0 is "ride", 1 is state "a" and 2 is state "b" of the note. -/
def locPartner (A B : ℕ → ℕ) (r c : ℕ) : ℕ :=
  if c < 3 then pairPartner (c % 3) (3 + c % 3) r
  else if c < 6 then pairPartner (c % 3) (6 + c % 3) r
  else if c < 9 then pairPartner (3 + c % 3) (6 + c % 3) r
  else if c < 12 then pairPartner (lo (c % 3)) (9 + c % 3) r
  else if c < 15 then pairPartner (9 + c % 3) (hi (c % 3)) r
  else if c < 18 then pairPartner (3 + lo (c % 3)) (12 + c % 3) r
  else if c < 21 then pairPartner (12 + c % 3) (3 + hi (c % 3)) r
  else if c < 24 then
    quadPartner (lo (c % 3)) (9 + c % 3) (12 + c % 3) (3 + hi (c % 3)) (A (c % 3)) r
  else quadPartner (hi (c % 3)) (9 + c % 3) (12 + c % 3) (3 + lo (c % 3)) (B (c % 3)) r

/-- The number of different local partners of local tile `r`. -/
def locDeg (A B : ℕ → ℕ) (r : ℕ) : ℕ := ((locFeats r).image (locPartner A B r)).card

/-- Three states as a function. -/
def st3 (a0 a1 a2 : ℕ) (p : ℕ) : ℕ := if p = 0 then a0 else if p = 1 then a1 else a2

/-- The number of merged pairs (both links of the pair in state 2): `μ` of the note. -/
def merged (a0 a1 a2 b0 b1 b2 : ℕ) : ℕ :=
  (if a0 = 2 ∧ b0 = 2 then 1 else 0) + (if a1 = 2 ∧ b1 = 2 then 1 else 0) +
    (if a2 = 2 ∧ b2 = 2 then 1 else 0)

/-- **Lemma 1, summed over `P_1, P_2, P_3, U_12, U_13, U_23`, modulo 2.** -/
theorem locDeg_sumP : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 →
    ∀ b0, b0 < 3 → ∀ b1, b1 < 3 → ∀ b2, b2 < 3 →
    (locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 0 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 1 +
      locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 2 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 9 +
      locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 10 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 11) % 2 =
    merged a0 a1 a2 b0 b1 b2 % 2 := by
  decide +kernel

/-- **Lemma 1, summed over `Q_1, Q_2, Q_3, W_12, W_13, W_23`, modulo 2.** -/
theorem locDeg_sumQ : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 →
    ∀ b0, b0 < 3 → ∀ b1, b1 < 3 → ∀ b2, b2 < 3 →
    (locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 3 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 4 +
      locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 5 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 12 +
      locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 13 + locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) 14) % 2 =
    merged a0 a1 a2 b0 b1 b2 % 2 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Lemma 1 for a merged pair:** `U_ij` and `W_ij` then have odd degree (3). -/
theorem locDeg_merged : ∀ a0, a0 < 3 → ∀ a1, a1 < 3 → ∀ a2, a2 < 3 →
    ∀ b0, b0 < 3 → ∀ b1, b1 < 3 → ∀ b2, b2 < 3 → ∀ p, p < 3 →
    st3 a0 a1 a2 p = 2 → st3 b0 b1 b2 p = 2 →
    locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) (9 + p) % 2 = 1 ∧
      locDeg (st3 a0 a1 a2) (st3 b0 b1 b2) (12 + p) % 2 = 1 := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The private features: the partner is the other tile. -/
theorem loc_pair_partner : ∀ c, c < 21 → ∀ r, r < 15 → ∀ r', r' < 15 → locHolds r c = true →
    locHolds r' c = true → r ≠ r' → locPartner (st3 0 0 0) (st3 0 0 0) r c = r' := by
  decide +kernel

theorem loc_al_holders : ∀ p, p < 3 → ∀ r, r < 15 →
    (locHolds r (21 + p) = true ↔ r = lo p ∨ r = 9 + p ∨ r = 12 + p ∨ r = 3 + hi p) := by
  decide

theorem loc_be_holders : ∀ p, p < 3 → ∀ r, r < 15 →
    (locHolds r (24 + p) = true ↔ r = hi p ∨ r = 9 + p ∨ r = 12 + p ∨ r = 3 + lo p) := by
  decide

/-- `h_k` is on `P_k` and `Q_k`, and makes them partners. -/
theorem loc_h : ∀ k, k < 3 → locHolds k k = true ∧ locHolds (3 + k) k = true ∧
    locPartner (st3 0 0 0) (st3 0 0 0) k k = 3 + k ∧
    locPartner (st3 0 0 0) (st3 0 0 0) (3 + k) k = k := by
  decide

theorem lo_hi : ∀ p, p < 3 → lo p < 2 ∧ 1 ≤ hi p ∧ hi p < 3 ∧ lo p < hi p := by decide

theorem lo_le (p : ℕ) : lo p ≤ 1 := by unfold lo; split_ifs <;> omega

theorem hi_le (p : ℕ) : hi p ≤ 2 := by unfold hi; split_ifs <;> omega

theorem pairPartner_lt {a b r : ℕ} (ha : a < 15) (hb : b < 15) : pairPartner a b r < 15 := by
  unfold pairPartner; split_ifs <;> assumption

theorem quadPartner_lt {a b c d s r : ℕ} (ha : a < 15) (hb : b < 15) (hc : c < 15)
    (hd : d < 15) : quadPartner a b c d s r < 15 := by
  unfold quadPartner; split_ifs <;> assumption

theorem locPartner_lt (A B : ℕ → ℕ) (r c : ℕ) : locPartner A B r c < 15 := by
  have h1 := lo_le (c % 3)
  have h2 := hi_le (c % 3)
  have h3 : c % 3 < 3 := Nat.mod_lt _ (by omega)
  unfold locPartner
  split_ifs
  all_goals first
    | exact pairPartner_lt (by omega) (by omega)
    | exact quadPartner_lt (by omega) (by omega) (by omega) (by omega)

theorem st3_eq (A : ℕ → ℕ) {k : ℕ} (hk : k < 3) : st3 (A 0) (A 1) (A 2) k = A k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem locPartner_st3 (A B : ℕ → ℕ) (r c : ℕ) :
    locPartner A B r c = locPartner (st3 (A 0) (A 1) (A 2)) (st3 (B 0) (B 1) (B 2)) r c := by
  unfold locPartner
  rw [st3_eq A (Nat.mod_lt c (by omega)), st3_eq B (Nat.mod_lt c (by omega))]

theorem locDeg_st3 (A B : ℕ → ℕ) (r : ℕ) :
    locDeg A B r = locDeg (st3 (A 0) (A 1) (A 2)) (st3 (B 0) (B 1) (B 2)) r := by
  unfold locDeg
  congr 1
  apply Finset.image_congr
  intro c _
  exact locPartner_st3 A B r c

theorem locPartner_lt21 (A B : ℕ → ℕ) {c : ℕ} (hc : c < 21) (r : ℕ) :
    locPartner A B r c = locPartner (st3 0 0 0) (st3 0 0 0) r c := by
  unfold locPartner
  split_ifs <;> first | rfl | (exfalso; omega)

theorem locPartner_al (A B : ℕ → ℕ) {p : ℕ} (hp : p < 3) (r : ℕ) :
    locPartner A B r (21 + p) = quadPartner (lo p) (9 + p) (12 + p) (3 + hi p) (A p) r := by
  have e : (21 + p) % 3 = p := by omega
  unfold locPartner
  rw [if_neg (show ¬ (21 + p < 3) by omega), if_neg (show ¬ (21 + p < 6) by omega),
    if_neg (show ¬ (21 + p < 9) by omega), if_neg (show ¬ (21 + p < 12) by omega),
    if_neg (show ¬ (21 + p < 15) by omega), if_neg (show ¬ (21 + p < 18) by omega),
    if_neg (show ¬ (21 + p < 21) by omega), if_pos (show 21 + p < 24 by omega), e]

theorem locPartner_be (A B : ℕ → ℕ) {p : ℕ} (hp : p < 3) (r : ℕ) :
    locPartner A B r (24 + p) = quadPartner (hi p) (9 + p) (12 + p) (3 + lo p) (B p) r := by
  have e : (24 + p) % 3 = p := by omega
  unfold locPartner
  rw [if_neg (show ¬ (24 + p < 3) by omega), if_neg (show ¬ (24 + p < 6) by omega),
    if_neg (show ¬ (24 + p < 9) by omega), if_neg (show ¬ (24 + p < 12) by omega),
    if_neg (show ¬ (24 + p < 15) by omega), if_neg (show ¬ (24 + p < 18) by omega),
    if_neg (show ¬ (24 + p < 21) by omega), if_neg (show ¬ (24 + p < 24) by omega), e]

theorem quadPartner_a (a b c d s : ℕ) :
    quadPartner a b c d s a = if s = 0 then b else if s = 1 then c else d := by
  simp [quadPartner]

theorem quadPartner_b {a b c d s : ℕ} (hba : b ≠ a) :
    quadPartner a b c d s b = if s = 0 then a else if s = 1 then d else c := by
  simp [quadPartner, hba]

theorem quadPartner_c {a b c d s : ℕ} (hca : c ≠ a) (hcb : c ≠ b) :
    quadPartner a b c d s c = if s = 0 then d else if s = 1 then a else b := by
  simp [quadPartner, hca, hcb]

theorem quadPartner_d {a b c d s : ℕ} (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    quadPartner a b c d s d = if s = 0 then c else if s = 1 then b else a := by
  simp [quadPartner, hda, hdb, hdc]

/-! ## Partners in a play that clears the board (Facts 2 and 3) -/

open Classical

section Del

variable {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}

/-- In the play, the move that deletes `f` from `t` goes between `t` and `u`. -/
def Del (b : Board) (x : ℕ) (ys : List ℕ) (t f u : ℕ) : Prop :=
  ∃ s ∈ steps b x ys, DeletesAt t f s = true ∧ s(s.1, s.2.1) = s(t, u)

theorem del_exists (h : Plays b x ys b') (hc : Cleared b') {t f : ℕ}
    (htf : (tile b t).testBit f = true) : ∃ u, Del b x ys t f u := by
  obtain ⟨s, hs, hd⟩ := h.exists_delete hc htf
  obtain ⟨o, -, -, he, -⟩ := h.partner hs hd
  exact ⟨o, s, hs, hd, he.symm⟩

theorem del_unique (h : Plays b x ys b') (hc : Cleared b') {t f u u' : ℕ}
    (h1 : Del b x ys t f u) (h2 : Del b x ys t f u') : u = u' := by
  obtain ⟨s, hs, hd, he⟩ := h1
  obtain ⟨s', hs', hd', he'⟩ := h2
  have := h.delete_unique hc hs hs' hd hd'
  subst this
  exact Sym2.congr_right.mp (he.symm.trans he')

theorem del_symm {t f u : ℕ} (h1 : Del b x ys t f u) : Del b x ys u f t := by
  obtain ⟨s, hs, hd, he⟩ := h1
  refine ⟨s, hs, ?_, by rw [he, Sym2.eq_swap]⟩
  simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
  refine ⟨?_, hd.2⟩
  have : u ∈ s(s.1, s.2.1) := by rw [he]; exact Sym2.mem_mk_right t u
  exact Sym2.mem_iff.mp this

theorem del_props (h : Plays b x ys b') {t f u : ℕ} (h1 : Del b x ys t f u) :
    t ≠ u ∧ (tile b t).testBit f = true ∧ (tile b u).testBit f = true := by
  obtain ⟨s, hs, hd, he⟩ := h1
  obtain ⟨hne, -, h3⟩ := h.step_props hs
  simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq] at hd
  have hf := h3 f hd.2
  rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [← e1, ← e2]; exact ⟨hne, hf.1, hf.2⟩
  · rw [← e1, ← e2]; exact ⟨fun e => hne e.symm, hf.2, hf.1⟩

theorem del_edge {t f u : ℕ} (h1 : Del b x ys t f u) : s(t, u) ∈ edges x ys := by
  obtain ⟨s, hs, -, he⟩ := h1
  rw [← he, edges_eq_map_steps b]
  exact List.mem_map_of_mem hs

theorem del_of_edge (h : Plays b x ys b') {t u : ℕ} (he : s(t, u) ∈ edges x ys) :
    ∃ f, Del b x ys t f u := by
  obtain ⟨s, hs, hse⟩ := (mem_edges_iff (b := b)).mp he
  obtain ⟨-, h2, -⟩ := h.step_props hs
  obtain ⟨f, hf⟩ := exists_testBit_of_ne_zero h2
  refine ⟨f, s, hs, ?_, hse⟩
  simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, hf⟩
  have : t ∈ s(s.1, s.2.1) := by rw [hse]; exact Sym2.mem_mk_left t u
  exact Sym2.mem_iff.mp this

theorem del_ne (h : Plays b x ys b') (hc : Cleared b') {a f u c u' : ℕ}
    (h1 : Del b x ys a f u) (h2 : Del b x ys c f u') (hca : c ≠ a) (hcu : c ≠ u) :
    u' ≠ a ∧ u' ≠ u := by
  constructor
  · rintro rfl
    exact hcu (del_unique h hc h1 (del_symm h2)).symm
  · rintro rfl
    exact hca (del_unique h hc (del_symm h2) (del_symm h1))

/-- A feature on exactly four tiles is deleted along one of the three pairings of them. -/
theorem del_quad (h : Plays b x ys b') (hc : Cleared b') {f a₁ a₂ a₃ a₄ : ℕ}
    (hhold : ∀ z, (tile b z).testBit f = true ↔ z = a₁ ∨ z = a₂ ∨ z = a₃ ∨ z = a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄)
    (h34 : a₃ ≠ a₄) :
    (Del b x ys a₁ f a₂ ∧ Del b x ys a₃ f a₄) ∨ (Del b x ys a₁ f a₃ ∧ Del b x ys a₂ f a₄) ∨
      (Del b x ys a₁ f a₄ ∧ Del b x ys a₂ f a₃) := by
  obtain ⟨u, hu⟩ := del_exists h hc ((hhold a₁).mpr (Or.inl rfl))
  obtain ⟨hne, -, huf⟩ := del_props h hu
  rcases (hhold u).mp huf with e | e | e | e <;> subst e
  · exact absurd rfl hne
  · obtain ⟨u3, h3⟩ := del_exists h hc ((hhold a₃).mpr (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨hne3, -, hu3⟩ := del_props h h3
    obtain ⟨n1, n2⟩ := del_ne h hc hu h3 (Ne.symm h13) (Ne.symm h23)
    rcases (hhold u3).mp hu3 with e | e | e | e <;> subst e
    · exact absurd rfl n1
    · exact absurd rfl n2
    · exact absurd rfl hne3
    · exact Or.inl ⟨hu, h3⟩
  · obtain ⟨u2, h2⟩ := del_exists h hc ((hhold a₂).mpr (Or.inr (Or.inl rfl)))
    obtain ⟨hne2, -, hu2⟩ := del_props h h2
    obtain ⟨n1, n2⟩ := del_ne h hc hu h2 (Ne.symm h12) h23
    rcases (hhold u2).mp hu2 with e | e | e | e <;> subst e
    · exact absurd rfl n1
    · exact absurd rfl hne2
    · exact absurd rfl n2
    · exact Or.inr (Or.inl ⟨hu, h2⟩)
  · obtain ⟨u2, h2⟩ := del_exists h hc ((hhold a₂).mpr (Or.inr (Or.inl rfl)))
    obtain ⟨hne2, -, hu2⟩ := del_props h h2
    obtain ⟨n1, n2⟩ := del_ne h hc hu h2 (Ne.symm h12) h24
    rcases (hhold u2).mp hu2 with e | e | e | e <;> subst e
    · exact absurd rfl n1
    · exact absurd rfl hne2
    · exact Or.inr (Or.inr ⟨hu, h2⟩)
    · exact absurd rfl n2

/-- The state of a link on four tiles of one gadget (base tile `B`) decides every partner. -/
theorem quad_spec (h : Plays b x ys b') (hc : Cleared b') {f B a₁ a₂ a₃ a₄ : ℕ}
    (hhold : ∀ z, (tile b z).testBit f = true ↔
      z = B + a₁ ∨ z = B + a₂ ∨ z = B + a₃ ∨ z = B + a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄)
    (h34 : a₃ ≠ a₄) {r : ℕ} (hr : r = a₁ ∨ r = a₂ ∨ r = a₃ ∨ r = a₄) :
    Del b x ys (B + r) f (B + quadPartner a₁ a₂ a₃ a₄
      (if Del b x ys (B + a₁) f (B + a₂) then 0
        else if Del b x ys (B + a₁) f (B + a₃) then 1 else 2) r) := by
  have i12 : B + a₁ ≠ B + a₂ := fun e => h12 (by omega)
  have i13 : B + a₁ ≠ B + a₃ := fun e => h13 (by omega)
  have i14 : B + a₁ ≠ B + a₄ := fun e => h14 (by omega)
  have i23 : B + a₂ ≠ B + a₃ := fun e => h23 (by omega)
  have i24 : B + a₂ ≠ B + a₄ := fun e => h24 (by omega)
  have i34 : B + a₃ ≠ B + a₄ := fun e => h34 (by omega)
  rcases del_quad h hc hhold i12 i13 i14 i23 i24 i34 with ⟨d1, d2⟩ | ⟨d1, d2⟩ | ⟨d1, d2⟩
  · rw [if_pos d1]
    rcases hr with rfl | rfl | rfl | rfl
    · rw [quadPartner_a]; simpa using d1
    · rw [quadPartner_b (Ne.symm h12)]; simpa using del_symm d1
    · rw [quadPartner_c (Ne.symm h13) (Ne.symm h23)]; simpa using d2
    · rw [quadPartner_d (Ne.symm h14) (Ne.symm h24) (Ne.symm h34)]; simpa using del_symm d2
  · have n : ¬ Del b x ys (B + a₁) f (B + a₂) := fun d => i23 (del_unique h hc d d1)
    rw [if_neg n, if_pos d1]
    rcases hr with rfl | rfl | rfl | rfl
    · rw [quadPartner_a]; simpa using d1
    · rw [quadPartner_b (Ne.symm h12)]; simpa using d2
    · rw [quadPartner_c (Ne.symm h13) (Ne.symm h23)]; simpa using del_symm d1
    · rw [quadPartner_d (Ne.symm h14) (Ne.symm h24) (Ne.symm h34)]; simpa using del_symm d2
  · have n2 : ¬ Del b x ys (B + a₁) f (B + a₂) := fun d => i24 (del_unique h hc d d1)
    have n3 : ¬ Del b x ys (B + a₁) f (B + a₃) := fun d => i34 (del_unique h hc d d1)
    rw [if_neg n2, if_neg n3]
    rcases hr with rfl | rfl | rfl | rfl
    · rw [quadPartner_a]; simpa using d1
    · rw [quadPartner_b (Ne.symm h12)]; simpa using d2
    · rw [quadPartner_c (Ne.symm h13) (Ne.symm h23)]; simpa using del_symm d2
    · rw [quadPartner_d (Ne.symm h14) (Ne.symm h24) (Ne.symm h34)]; simpa using del_symm d1

/-- The degrees of the used-pair graph, summed over a set of tiles, have the parity of the
number of ends of the play in the set. -/
theorem sum_degree_mod (h : Plays b x ys b') (S : Finset ℕ) :
    (∑ t ∈ S, degree x ys t) % 2 =
      ((if x ∈ S then 1 else 0) + (if lastTile x ys ∈ S then 1 else 0)) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun t _ => h.degree_mod_two t),
    ← Finset.sum_nat_mod, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']

end Del

/-! ## The states of the links in a solution of J(G) -/

section OnlyIfJ

variable {G : Graph} {x : ℕ} {ys : List ℕ} {b' : Board}

/-- The state of `al_p` at `v`: 0 if it pairs `P_i` with `U_p` (rides), 1 if `P_i` with
`W_p`, 2 otherwise (`P_i` with `Q_j`). -/
noncomputable def stAl (G : Graph) (x : ℕ) (ys : List ℕ) (v p : ℕ) : ℕ :=
  if Del (boardJ G) x ys (15 * v + lo p) (27 * v + (21 + p)) (15 * v + (9 + p)) then 0
  else if Del (boardJ G) x ys (15 * v + lo p) (27 * v + (21 + p)) (15 * v + (12 + p)) then 1
  else 2

/-- The state of `be_p` at `v`: 0 if it pairs `P_j` with `U_p` (rides), 1 if `P_j` with
`W_p`, 2 otherwise (`P_j` with `Q_i`). -/
noncomputable def stBe (G : Graph) (x : ℕ) (ys : List ℕ) (v p : ℕ) : ℕ :=
  if Del (boardJ G) x ys (15 * v + hi p) (27 * v + (24 + p)) (15 * v + (9 + p)) then 0
  else if Del (boardJ G) x ys (15 * v + hi p) (27 * v + (24 + p)) (15 * v + (12 + p)) then 1
  else 2

theorem stAl_lt (G : Graph) (x : ℕ) (ys : List ℕ) (v p : ℕ) : stAl G x ys v p < 3 := by
  unfold stAl; split_ifs <;> omega

theorem stBe_lt (G : Graph) (x : ℕ) (ys : List ℕ) (v p : ℕ) : stBe G x ys v p < 3 := by
  unfold stBe; split_ifs <;> omega

theorem testBit_loc (G : Graph) {v c z : ℕ} (hv : v < G.n) (hc : c < 27) :
    (tile (boardJ G) z).testBit (27 * v + c) = true ↔
      ∃ r, r < 15 ∧ z = 15 * v + r ∧ locHolds r c = true := by
  rw [testBit_boardJ]; exact holdsJ_loc G hv hc

theorem del_lt (hp : Plays (boardJ G) x ys b') {t f u : ℕ} (h : Del (boardJ G) x ys t f u) :
    u < 15 * G.n := by
  obtain ⟨-, -, hu⟩ := del_props hp h
  rw [testBit_boardJ] at hu
  exact holdsJ_tile_lt G hu

/-- **Every partner of a gadget feature, from the states of the links.** -/
theorem partner_loc (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v r c : ℕ}
    (hv : v < G.n) (hr : r < 15) (hc27 : c < 27) (hl : locHolds r c = true) :
    Del (boardJ G) x ys (15 * v + r) (27 * v + c)
      (15 * v + locPartner (stAl G x ys v) (stBe G x ys v) r c) := by
  by_cases h21 : c < 21
  · obtain ⟨u, hu⟩ := del_exists hp hc ((testBit_loc G hv hc27).mpr ⟨r, hr, rfl, hl⟩)
    obtain ⟨hne, -, huf⟩ := del_props hp hu
    obtain ⟨r', hr', rfl, hl'⟩ := (testBit_loc G hv hc27).mp huf
    have hrr : r ≠ r' := fun e => hne (by rw [e])
    rw [locPartner_lt21 _ _ h21, loc_pair_partner c h21 r hr r' hr' hl hl' hrr]
    exact hu
  · by_cases h24 : c < 24
    · obtain ⟨p, rfl⟩ : ∃ p, c = 21 + p := ⟨c - 21, by omega⟩
      have hp3 : p < 3 := by omega
      obtain ⟨l1, l2, l3, l4⟩ := lo_hi p hp3
      rw [locPartner_al _ _ hp3]
      exact quad_spec hp hc (B := 15 * v)
        (fun z => by
          rw [testBit_loc G hv hc27]
          constructor
          · rintro ⟨r', hr', rfl, hl'⟩
            rcases (loc_al_holders p hp3 r' hr').mp hl' with e | e | e | e <;> rw [e] <;> simp
          · rintro (e | e | e | e) <;> subst e
            · exact ⟨lo p, by omega, rfl, (loc_al_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨9 + p, by omega, rfl, (loc_al_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨12 + p, by omega, rfl, (loc_al_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨3 + hi p, by omega, rfl, (loc_al_holders p hp3 _ (by omega)).mpr (by simp)⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ((loc_al_holders p hp3 r hr).mp hl)
    · obtain ⟨p, rfl⟩ : ∃ p, c = 24 + p := ⟨c - 24, by omega⟩
      have hp3 : p < 3 := by omega
      obtain ⟨l1, l2, l3, l4⟩ := lo_hi p hp3
      rw [locPartner_be _ _ hp3]
      exact quad_spec hp hc (B := 15 * v)
        (fun z => by
          rw [testBit_loc G hv hc27]
          constructor
          · rintro ⟨r', hr', rfl, hl'⟩
            rcases (loc_be_holders p hp3 r' hr').mp hl' with e | e | e | e <;> rw [e] <;> simp
          · rintro (e | e | e | e) <;> subst e
            · exact ⟨hi p, by omega, rfl, (loc_be_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨9 + p, by omega, rfl, (loc_be_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨12 + p, by omega, rfl, (loc_be_holders p hp3 _ (by omega)).mpr (by simp)⟩
            · exact ⟨3 + lo p, by omega, rfl, (loc_be_holders p hp3 _ (by omega)).mpr (by simp)⟩)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ((loc_be_holders p hp3 r hr).mp hl)

/-- The external link at port `k` of `v` is active: an edge `vw` uses port `k` at `v`, and its
link does not pair `P_k(v)` with `Q_k(v)`. -/
def extAct (G : Graph) (x : ℕ) (ys : List ℕ) (v k : ℕ) : Prop :=
  ∃ w, w < G.n ∧ G.adj v w = true ∧ port G v w = k ∧
    ¬ Del (boardJ G) x ys (15 * v + k) (featX G v w) (15 * v + (3 + k))

/-- **Lemma 1.** The degree of a tile of the gadget at `v` in the graph of used pairs: its
number of local partners, plus one if it is `P_k` or `Q_k` and the external link at port `k`
is active. -/
theorem degree_loc (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v r : ℕ} (hv : v < G.n) (hr : r < 15) :
    degree x ys (15 * v + r) = locDeg (stAl G x ys v) (stBe G x ys v) r +
      (if r < 6 ∧ extAct G x ys v (r % 3) then 1 else 0) := by
  have hbound : ∀ u, s(15 * v + r, u) ∈ edges x ys → u < 15 * G.n := fun u he => by
    obtain ⟨f, hf⟩ := del_of_edge hp he
    exact del_lt hp hf
  rw [degree, countP_eq_card_nbrs hp.edges_nodup hbound]
  set A := stAl G x ys v with hA
  set B := stBe G x ys v with hB
  set Nloc := (locFeats r).image (fun c => 15 * v + locPartner A B r c) with hNloc
  have hcardloc : Nloc.card = locDeg A B r := by
    have e : (locFeats r).image (fun c => 15 * v + locPartner A B r c) =
        ((locFeats r).image (locPartner A B r)).image (fun r' => 15 * v + r') := by
      rw [Finset.image_image]; rfl
    rw [hNloc, e, Finset.card_image_of_injective _ (fun a b h => Nat.add_left_cancel h)]
    rfl
  have hmem : ∀ u, u ∈ nbrs (edges x ys) (15 * G.n) (15 * v + r) ↔ u ∈ Nloc ∨
      (r < 6 ∧ ∃ w, w < G.n ∧ G.adj v w = true ∧ port G v w = r % 3 ∧
        Del (boardJ G) x ys (15 * v + r) (featX G v w) u) := by
    intro u
    simp only [nbrs, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, he⟩
      obtain ⟨f, hf⟩ := del_of_edge hp he
      obtain ⟨-, htf, -⟩ := del_props hp hf
      rw [testBit_boardJ, holdsJ_iff] at htf
      have e1 : (15 * v + r) / 15 = v := by omega
      have e2 : (15 * v + r) % 15 = r := by omega
      rw [e1, e2] at htf
      obtain ⟨-, ⟨hf27, hfv, hl⟩ | ⟨h6, w, hw, ha, hport, rfl⟩⟩ := htf
      · left
        have hf' : 27 * v + f % 27 = f := by omega
        have hd := partner_loc hp hc hv hr (Nat.mod_lt f (by omega)) hl
        rw [hf'] at hd
        rw [del_unique hp hc hf hd]
        exact Finset.mem_image.mpr ⟨f % 27, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hl⟩, rfl⟩
      · right
        exact ⟨h6, w, hw, ha, hport, hf⟩
    · rintro (hu | ⟨-, w, hw, ha, hport, hd⟩)
      · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hu
        simp only [locFeats, Finset.mem_filter, Finset.mem_range] at hc'
        have hd := partner_loc hp hc hv hr hc'.1 hc'.2
        exact ⟨del_lt hp hd, del_edge hd⟩
      · exact ⟨del_lt hp hd, del_edge hd⟩
  by_cases hext : r < 6 ∧ ∃ w, w < G.n ∧ G.adj v w = true ∧ port G v w = r % 3
  · obtain ⟨h6, w₀, hw₀, ha₀, hport₀⟩ := hext
    have hwv : G.adj w₀ v = true := by rw [hG.symm]; exact ha₀
    have hpu := port_lt_three G hG hdeg ha₀
    have hpw := port_lt_three G hG hdeg hwv
    have hvw : v ≠ w₀ := fun e => by rw [e, hG.irrefl] at ha₀; exact Bool.false_ne_true ha₀
    have hhold : ∀ z, (tile (boardJ G) z).testBit (featX G v w₀) = true ↔
        z = 15 * v + port G v w₀ ∨ z = 15 * v + 3 + port G v w₀ ∨
        z = 15 * w₀ + port G w₀ v ∨ z = 15 * w₀ + 3 + port G w₀ v := fun z => by
      rw [testBit_boardJ]; exact holdsJ_featX G hG ha₀ hpu hpw
    have htx : (tile (boardJ G) (15 * v + r)).testBit (featX G v w₀) = true :=
      (hhold _).mpr (by omega)
    obtain ⟨u₀, hu₀⟩ := del_exists hp hc htx
    have hN : nbrs (edges x ys) (15 * G.n) (15 * v + r) = insert u₀ Nloc := by
      ext u
      rw [hmem, Finset.mem_insert]
      constructor
      · rintro (h | ⟨-, w, -, ha, hport, hd⟩)
        · exact Or.inr h
        · left
          have : w = w₀ := port_inj G ha ha₀ (hport.trans hport₀.symm)
          subst this
          exact del_unique hp hc hd hu₀
      · rintro (rfl | h)
        · exact Or.inr ⟨h6, w₀, hw₀, ha₀, hport₀, hu₀⟩
        · exact Or.inl h
    rw [hN]
    obtain ⟨k, hk, hrk⟩ : ∃ k, k < 3 ∧ (r = k ∨ r = 3 + k) :=
      ⟨r % 3, Nat.mod_lt _ (by omega), by omega⟩
    have hk' : r % 3 = k := by omega
    have hportk : port G v w₀ = k := by omega
    obtain ⟨lk1, lk2, lk3, lk4⟩ := loc_h k hk
    by_cases hride : Del (boardJ G) x ys (15 * v + k) (featX G v w₀) (15 * v + (3 + k))
    · have hnot : ¬ extAct G x ys v (r % 3) := by
        rintro ⟨w, -, ha, hport, hnr⟩
        have : w = w₀ := port_inj G ha ha₀ (by omega)
        subst this
        rw [hk'] at hnr
        exact hnr hride
      rw [if_neg (fun h => hnot h.2)]
      have hin : u₀ ∈ Nloc := by
        rcases hrk with rfl | rfl
        · have e : u₀ = 15 * v + (3 + r) := del_unique hp hc hu₀ hride
          rw [e, hNloc]
          refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), lk1⟩, ?_⟩
          rw [locPartner_lt21 _ _ (by omega), lk3]
        · have e : u₀ = 15 * v + k := del_unique hp hc hu₀ (del_symm hride)
          rw [e, hNloc]
          refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), lk2⟩, ?_⟩
          rw [locPartner_lt21 _ _ (by omega), lk4]
      rw [Finset.insert_eq_of_mem hin, hcardloc, Nat.add_zero]
    · have hyes : extAct G x ys v (r % 3) :=
        ⟨w₀, hw₀, ha₀, hport₀, by rw [hk']; exact hride⟩
      rw [if_pos ⟨h6, hyes⟩]
      have hout : u₀ ∉ Nloc := by
        intro hin
        obtain ⟨c, -, hc'⟩ := Finset.mem_image.mp hin
        have hlt := locPartner_lt A B r c
        obtain ⟨hne, -, hu⟩ := del_props hp hu₀
        rcases (hhold u₀).mp hu with e | e | e | e
        · rcases hrk with rfl | rfl
          · exact hne (by omega)
          · have e' : u₀ = 15 * v + k := by omega
            rw [e'] at hu₀
            exact hride (del_symm hu₀)
        · rcases hrk with rfl | rfl
          · have e' : u₀ = 15 * v + (3 + r) := by omega
            rw [e'] at hu₀
            exact hride hu₀
          · exact hne (by omega)
        · omega
        · omega
      rw [Finset.card_insert_of_notMem hout, hcardloc]
  · have hN : nbrs (edges x ys) (15 * G.n) (15 * v + r) = Nloc := by
      ext u
      rw [hmem]
      constructor
      · rintro (h | ⟨h6, w, hw, ha, hport, -⟩)
        · exact h
        · exact absurd ⟨h6, w, hw, ha, hport⟩ hext
      · exact Or.inl
    rw [hN, hcardloc]
    have : ¬ (r < 6 ∧ extAct G x ys v (r % 3)) := by
      rintro ⟨h6, w, hw, ha, hport, -⟩
      exact hext ⟨h6, w, hw, ha, hport⟩
    rw [if_neg this, Nat.add_zero]

theorem degree_P (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v k : ℕ} (hv : v < G.n) (hk : k < 3) :
    degree x ys (15 * v + k) = locDeg (stAl G x ys v) (stBe G x ys v) k +
      (if extAct G x ys v k then 1 else 0) := by
  rw [degree_loc hG hdeg hp hc hv (by omega), Nat.mod_eq_of_lt hk]
  by_cases h : extAct G x ys v k
  · rw [if_pos (show k < 6 ∧ extAct G x ys v k from ⟨by omega, h⟩), if_pos h]
  · rw [if_neg (fun h' : k < 6 ∧ extAct G x ys v k => h h'.2), if_neg h]

theorem degree_Q (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v k : ℕ} (hv : v < G.n) (hk : k < 3) :
    degree x ys (15 * v + (3 + k)) = locDeg (stAl G x ys v) (stBe G x ys v) (3 + k) +
      (if extAct G x ys v k then 1 else 0) := by
  rw [degree_loc hG hdeg hp hc hv (by omega), show (3 + k) % 3 = k by omega]
  by_cases h : extAct G x ys v k
  · rw [if_pos (show 3 + k < 6 ∧ extAct G x ys v k from ⟨by omega, h⟩), if_pos h]
  · rw [if_neg (fun h' : 3 + k < 6 ∧ extAct G x ys v k => h h'.2), if_neg h]

theorem degree_UW (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v r : ℕ} (hv : v < G.n) (h6 : 6 ≤ r)
    (hr : r < 15) :
    degree x ys (15 * v + r) = locDeg (stAl G x ys v) (stBe G x ys v) r := by
  rw [degree_loc hG hdeg hp hc hv hr,
    if_neg (fun h : r < 6 ∧ extAct G x ys v (r % 3) => absurd h.1 (by omega)), Nat.add_zero]

/-! ## The sides of a gadget and Lemma 2 -/

/-- The tiles `P_1, P_2, P_3, U_12, U_13, U_23` of the gadget at `v`. -/
def sideP (v : ℕ) : Finset ℕ := ({0, 1, 2, 9, 10, 11} : Finset ℕ).image (fun r => 15 * v + r)

/-- The tiles `Q_1, Q_2, Q_3, W_12, W_13, W_23` of the gadget at `v`. -/
def sideQ (v : ℕ) : Finset ℕ := ({3, 4, 5, 12, 13, 14} : Finset ℕ).image (fun r => 15 * v + r)

theorem mem_sideP {v t : ℕ} :
    t ∈ sideP v ↔ t / 15 = v ∧ (t % 15 < 3 ∨ (9 ≤ t % 15 ∧ t % 15 < 12)) := by
  simp only [sideP, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩; omega
  · intro h; exact ⟨t % 15, by omega, by omega⟩

theorem mem_sideQ {v t : ℕ} :
    t ∈ sideQ v ↔ t / 15 = v ∧ ((3 ≤ t % 15 ∧ t % 15 < 6) ∨ 12 ≤ t % 15) := by
  simp only [sideQ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, hr, rfl⟩; omega
  · intro h; exact ⟨t % 15, by omega, by omega⟩

theorem sum_sideP (f : ℕ → ℕ) (v : ℕ) : ∑ t ∈ sideP v, f t =
    f (15 * v + 0) + f (15 * v + 1) + f (15 * v + 2) + f (15 * v + 9) + f (15 * v + 10) +
      f (15 * v + 11) := by
  rw [sideP, Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

theorem sum_sideQ (f : ℕ → ℕ) (v : ℕ) : ∑ t ∈ sideQ v, f t =
    f (15 * v + (3 + 0)) + f (15 * v + (3 + 1)) + f (15 * v + (3 + 2)) + f (15 * v + 12) +
      f (15 * v + 13) + f (15 * v + 14) := by
  rw [sideQ, Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- The number of active external links at `v`; `s_v` of the note. -/
noncomputable def sDeg (G : Graph) (x : ℕ) (ys : List ℕ) (v : ℕ) : ℕ :=
  (if extAct G x ys v 0 then 1 else 0) + (if extAct G x ys v 1 then 1 else 0) +
    (if extAct G x ys v 2 then 1 else 0)

/-- The number of merged pairs at `v`; `μ` of the note. -/
noncomputable def muJ (G : Graph) (x : ℕ) (ys : List ℕ) (v : ℕ) : ℕ :=
  merged (stAl G x ys v 0) (stAl G x ys v 1) (stAl G x ys v 2)
    (stBe G x ys v 0) (stBe G x ys v 1) (stBe G x ys v 2)

/-- **`s_v = o_P + μ` modulo 2** (proof of Lemma 2), with the number of odd tiles on the P/U
side replaced by the number of ends of the play there. -/
theorem parity_P (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v : ℕ} (hv : v < G.n) :
    (sDeg G x ys v + muJ G x ys v) % 2 =
      ((if x ∈ sideP v then 1 else 0) + (if lastTile x ys ∈ sideP v then 1 else 0)) % 2 := by
  rw [← sum_degree_mod hp (sideP v), sum_sideP,
    degree_P hG hdeg hp hc hv (k := 0) (by omega), degree_P hG hdeg hp hc hv (k := 1) (by omega),
    degree_P hG hdeg hp hc hv (k := 2) (by omega),
    degree_UW hG hdeg hp hc hv (r := 9) (by omega) (by omega),
    degree_UW hG hdeg hp hc hv (r := 10) (by omega) (by omega),
    degree_UW hG hdeg hp hc hv (r := 11) (by omega) (by omega),
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) 0, locDeg_st3 (stAl G x ys v) (stBe G x ys v) 1,
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) 2, locDeg_st3 (stAl G x ys v) (stBe G x ys v) 9,
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) 10, locDeg_st3 (stAl G x ys v) (stBe G x ys v) 11]
  have h := locDeg_sumP _ (stAl_lt G x ys v 0) _ (stAl_lt G x ys v 1) _ (stAl_lt G x ys v 2)
    _ (stBe_lt G x ys v 0) _ (stBe_lt G x ys v 1) _ (stBe_lt G x ys v 2)
  unfold sDeg muJ
  omega

/-- The same for the Q/W side. -/
theorem parity_Q (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v : ℕ} (hv : v < G.n) :
    (sDeg G x ys v + muJ G x ys v) % 2 =
      ((if x ∈ sideQ v then 1 else 0) + (if lastTile x ys ∈ sideQ v then 1 else 0)) % 2 := by
  rw [← sum_degree_mod hp (sideQ v), sum_sideQ,
    degree_Q hG hdeg hp hc hv (k := 0) (by omega), degree_Q hG hdeg hp hc hv (k := 1) (by omega),
    degree_Q hG hdeg hp hc hv (k := 2) (by omega),
    degree_UW hG hdeg hp hc hv (r := 12) (by omega) (by omega),
    degree_UW hG hdeg hp hc hv (r := 13) (by omega) (by omega),
    degree_UW hG hdeg hp hc hv (r := 14) (by omega) (by omega),
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) (3 + 0),
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) (3 + 1),
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) (3 + 2),
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) 12, locDeg_st3 (stAl G x ys v) (stBe G x ys v) 13,
    locDeg_st3 (stAl G x ys v) (stBe G x ys v) 14]
  have h := locDeg_sumQ _ (stAl_lt G x ys v 0) _ (stAl_lt G x ys v 1) _ (stAl_lt G x ys v 2)
    _ (stBe_lt G x ys v 0) _ (stBe_lt G x ys v 1) _ (stBe_lt G x ys v 2)
  unfold sDeg muJ
  simp only [Nat.reduceAdd] at h ⊢
  omega

/-- A merged pair makes `U_p` and `W_p` the two ends of the play. -/
theorem merged_ends (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v p : ℕ} (hv : v < G.n) (hp3 : p < 3)
    (ha : stAl G x ys v p = 2) (hb : stBe G x ys v p = 2) :
    (15 * v + (9 + p) = x ∨ 15 * v + (9 + p) = lastTile x ys) ∧
      (15 * v + (12 + p) = x ∨ 15 * v + (12 + p) = lastTile x ys) := by
  have h := locDeg_merged _ (stAl_lt G x ys v 0) _ (stAl_lt G x ys v 1) _ (stAl_lt G x ys v 2)
    _ (stBe_lt G x ys v 0) _ (stBe_lt G x ys v 1) _ (stBe_lt G x ys v 2) p hp3
    (by rw [st3_eq _ hp3]; exact ha) (by rw [st3_eq _ hp3]; exact hb)
  rw [← locDeg_st3, ← locDeg_st3,
    ← degree_UW hG hdeg hp hc hv (r := 9 + p) (by omega) (by omega),
    ← degree_UW hG hdeg hp hc hv (r := 12 + p) (by omega) (by omega)] at h
  exact ⟨hp.eq_of_odd_degree h.1, hp.eq_of_odd_degree h.2⟩

/-! ## The subgraph H of edges whose link is active -/

/-- `u ≠ w` and the play moves between a tile of `u` and a tile of `w`. -/
def crossJ (E : List (Sym2 ℕ)) (u w : ℕ) : Prop :=
  u ≠ w ∧ ∃ t t', s(t, t') ∈ E ∧ t / 15 = u ∧ t' / 15 = w

theorem crossJ_symm {E : List (Sym2 ℕ)} {u w : ℕ} (h : crossJ E u w) : crossJ E w u := by
  obtain ⟨hne, t, t', hE, ht, ht'⟩ := h
  exact ⟨Ne.symm hne, t', t, by rw [Sym2.eq_swap]; exact hE, ht', ht⟩

/-- Two tiles of different gadgets share only the external link of an edge between them. -/
theorem cross_feat (G : Graph) {t t' f : ℕ} (ht : holdsJ G t f = true)
    (ht' : holdsJ G t' f = true) (hne : t / 15 ≠ t' / 15) :
    G.adj (t / 15) (t' / 15) = true ∧ f = featX G (t / 15) (t' / 15) ∧ t % 15 < 6 ∧
      port G (t / 15) (t' / 15) = t % 15 % 3 := by
  rw [holdsJ_iff] at ht ht'
  obtain ⟨htn, ⟨hf, hfv, -⟩ | ⟨h6, w₁, hw₁, ha₁, hp₁, rfl⟩⟩ := ht
  · exfalso
    obtain ⟨-, ⟨-, hfv', -⟩ | ⟨-, w₂, -, -, -, hx⟩⟩ := ht'
    · exact hne (hfv.symm.trans hfv')
    · have := featX_ge G (t' / 15) w₂; omega
  · obtain ⟨htn', ⟨hf', -, -⟩ | ⟨-, w₂, hw₂, -, -, hx⟩⟩ := ht'
    · have := featX_ge G (t / 15) w₁; omega
    · rcases featX_inj G (by omega) hw₁ (by omega) hw₂ hx with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1 hne
      · subst h2
        exact ⟨ha₁, rfl, h6, hp₁⟩

theorem crossJ_props (hp : Plays (boardJ G) x ys b') {u w : ℕ}
    (h : crossJ (edges x ys) u w) : u < G.n ∧ w < G.n ∧ G.adj u w = true := by
  obtain ⟨hne, t, t', he, rfl, rfl⟩ := h
  obtain ⟨f, hf⟩ := del_of_edge hp he
  obtain ⟨-, ht, ht'⟩ := del_props hp hf
  rw [testBit_boardJ] at ht ht'
  have h1 := holdsJ_tile_lt G ht
  have h2 := holdsJ_tile_lt G ht'
  exact ⟨by omega, by omega, (cross_feat G ht ht' hne).1⟩

/-- **The edges of H are the edges with an active link.** -/
theorem crossJ_iff (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') {v w : ℕ} :
    crossJ (edges x ys) v w ↔ w < G.n ∧ G.adj v w = true ∧
      ¬ Del (boardJ G) x ys (15 * v + port G v w) (featX G v w)
        (15 * v + (3 + port G v w)) := by
  constructor
  · intro hcross
    obtain ⟨-, hw, ha⟩ := crossJ_props hp hcross
    refine ⟨hw, ha, fun hride => ?_⟩
    obtain ⟨hne, t, t', he, rfl, rfl⟩ := hcross
    obtain ⟨f, hf⟩ := del_of_edge hp he
    obtain ⟨-, ht, ht'⟩ := del_props hp hf
    rw [testBit_boardJ] at ht ht'
    obtain ⟨-, rfl, h6, hport⟩ := cross_feat G ht ht' hne
    have hpl := port_lt_three G hG hdeg ha
    rcases (show t = 15 * (t / 15) + port G (t / 15) (t' / 15) ∨
        t = 15 * (t / 15) + (3 + port G (t / 15) (t' / 15)) by omega) with e | e
    · rw [← e] at hride
      have := del_unique hp hc hf hride
      omega
    · rw [← e] at hride
      have := del_unique hp hc hf (del_symm hride)
      omega
  · rintro ⟨hw, ha, hnride⟩
    have hwv : G.adj w v = true := by rw [hG.symm]; exact ha
    have hpu := port_lt_three G hG hdeg ha
    have hpw := port_lt_three G hG hdeg hwv
    have hvw : v ≠ w := fun e => by rw [e, hG.irrefl] at ha; exact Bool.false_ne_true ha
    have hhold : ∀ z, (tile (boardJ G) z).testBit (featX G v w) = true ↔
        z = 15 * v + port G v w ∨ z = 15 * v + 3 + port G v w ∨
        z = 15 * w + port G w v ∨ z = 15 * w + 3 + port G w v := fun z => by
      rw [testBit_boardJ]; exact holdsJ_featX G hG ha hpu hpw
    obtain ⟨u, hu⟩ := del_exists hp hc ((hhold (15 * v + port G v w)).mpr (Or.inl rfl))
    obtain ⟨hne, -, huf⟩ := del_props hp hu
    rcases (hhold u).mp huf with e | e | e | e
    · exact absurd e.symm hne
    · have e' : u = 15 * v + (3 + port G v w) := by omega
      rw [e'] at hu
      exact absurd hu hnride
    · exact ⟨hvw, 15 * v + port G v w, u, del_edge hu, by omega, by omega⟩
    · exact ⟨hvw, 15 * v + port G v w, u, del_edge hu, by omega, by omega⟩

/-- **`s_v` is the degree of `v` in H.** -/
theorem card_crossJ (hG : G.Simple) (hdeg : ∀ v, v < G.n → deg G v ≤ 3)
    (hp : Plays (boardJ G) x ys b') (hc : Cleared b') (v : ℕ) :
    ((Finset.range G.n).filter (crossJ (edges x ys) v)).card = sDeg G x ys v := by
  have himg : ((Finset.range G.n).filter (crossJ (edges x ys) v)).image (port G v) =
      (Finset.range 3).filter (extAct G x ys v) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨w, ⟨hw, hcr⟩, rfl⟩
      obtain ⟨-, ha, hnr⟩ := (crossJ_iff hG hdeg hp hc).mp hcr
      exact ⟨port_lt_three G hG hdeg ha, w, hw, ha, rfl, hnr⟩
    · rintro ⟨hk, w, hw, ha, rfl, hnr⟩
      exact ⟨w, ⟨hw, (crossJ_iff hG hdeg hp hc).mpr ⟨hw, ha, hnr⟩⟩, rfl⟩
  have hinj : Set.InjOn (port G v)
      ((Finset.range G.n).filter (crossJ (edges x ys) v) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    exact port_inj G ((crossJ_iff hG hdeg hp hc).mp ha.2).2.1
      ((crossJ_iff hG hdeg hp hc).mp hb.2).2.1 hab
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_filter, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  rfl

/-- Along the play, the gadgets of consecutive tiles are equal or joined in H. -/
theorem reach_of_walk15 (E : List (Sym2 ℕ)) : ∀ (x : ℕ) (ys : List ℕ),
    (∀ e ∈ edges x ys, e ∈ E) →
    ∀ z ∈ x :: ys, Relation.ReflTransGen (crossJ E) (x / 15) (z / 15)
  | x, [], _, z, hz => by
    rw [List.mem_singleton] at hz; subst hz; exact Relation.ReflTransGen.refl
  | x, y :: ys, hE, z, hz => by
    have hxy : Relation.ReflTransGen (crossJ E) (x / 15) (y / 15) := by
      by_cases h : x / 15 = y / 15
      · rw [h]
      · exact Relation.ReflTransGen.single ⟨h, x, y, hE _ (by simp [edges]), rfl, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Relation.ReflTransGen.refl
    · exact hxy.trans (reach_of_walk15 E y ys (fun e he => hE e (by simp [edges, he])) z hz)

theorem tileJ_ne_zero (G : Graph) {t : ℕ} (ht : t < 15 * G.n) : tile (boardJ G) t ≠ 0 := by
  obtain ⟨c, hc, hl⟩ := loc_some (t % 15) (Nat.mod_lt _ (by omega))
  intro h0
  have : (tile (boardJ G) t).testBit (27 * (t / 15) + c) = true := by
    rw [testBit_boardJ, holdsJ_int G ht (by omega) hc]; simp [hl]
  rw [h0, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

end OnlyIfJ

/-- **Theorem 5, "only if".** If `J(G)` can be cleared without teleports, for a simple graph `G`
with at least two vertices and maximum degree at most 3, then `G` has a Hamiltonian cycle. -/
theorem theorem5_onlyIf (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → deg G v ≤ 3) (hsol : Solvable (boardJ G)) :
    ∃ v₁ rest, HamiltonianCycle G v₁ rest := by
  obtain ⟨x, ys, b', hp, hc⟩ := hsol
  set E := edges x ys with hE
  set L := lastTile x ys with hL
  have hcard : ∀ v, ((Finset.range G.n).filter (crossJ E v)).card = sDeg G x ys v :=
    fun v => card_crossJ hG hdeg hp hc v
  -- the handshake lemma: the degrees of H add up to an even number
  have hhand := even_sum_degrees G.n (crossJ E) (fun a b h => crossJ_symm h) (fun a h => h.1 rfl)
  have hone : ∀ v₀, v₀ < G.n → (∀ v, v < G.n → v ≠ v₀ → sDeg G x ys v % 2 = 0) →
      sDeg G x ys v₀ % 2 = 0 := by
    intro v₀ hv₀ hothers
    have hh := hhand
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hv₀)] at hh
    have hrest : (∑ w ∈ (Finset.range G.n).erase v₀,
        ((Finset.range G.n).filter (crossJ E w)).card) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero]
      · rfl
      · intro w hw
        simp only [Finset.mem_erase, Finset.mem_range] at hw
        rw [hcard w]; exact hothers w hw.2 hw.1
    obtain ⟨k, hk⟩ := hh
    rw [hcard v₀] at hk
    omega
  -- a gadget away from both ends of the play, without merged pairs, has even s_v
  have hfar : ∀ v, v < G.n → x / 15 ≠ v → L / 15 ≠ v →
      (∀ p, p < 3 → ¬ (stAl G x ys v p = 2 ∧ stBe G x ys v p = 2)) → sDeg G x ys v % 2 = 0 := by
    intro v hv hxv hLv hnm
    have h := parity_P hG hdeg hp hc hv
    have hx : x ∉ sideP v := fun hm => hxv (mem_sideP.mp hm).1
    have hL' : L ∉ sideP v := fun hm => hLv (mem_sideP.mp hm).1
    have hmu0 : muJ G x ys v = 0 := by
      unfold muJ merged
      rw [if_neg (hnm 0 (by omega)), if_neg (hnm 1 (by omega)), if_neg (hnm 2 (by omega))]
    rw [if_neg hx, if_neg hL', hmu0] at h
    omega
  -- Lemma 2: every s_v is even
  have heven : ∀ v, v < G.n → sDeg G x ys v % 2 = 0 := by
    by_cases hm : ∃ v₀ p₀, v₀ < G.n ∧ p₀ < 3 ∧ stAl G x ys v₀ p₀ = 2 ∧ stBe G x ys v₀ p₀ = 2
    · obtain ⟨v₀, p₀, hv₀, hp₀, ha₀, hb₀⟩ := hm
      obtain ⟨hU, hW⟩ := merged_ends hG hdeg hp hc hv₀ hp₀ ha₀ hb₀
      have hx15 : x / 15 = v₀ := by
        rcases hU with h | h <;> rcases hW with h' | h' <;> omega
      have hL15 : L / 15 = v₀ := by
        rcases hU with h | h <;> rcases hW with h' | h' <;> omega
      have honly : ∀ v, v < G.n → v ≠ v₀ → ∀ p, p < 3 →
          ¬ (stAl G x ys v p = 2 ∧ stBe G x ys v p = 2) := by
        intro v hv hvv p hp3 ⟨ha, hb⟩
        obtain ⟨hU', -⟩ := merged_ends hG hdeg hp hc hv hp3 ha hb
        rcases hU' with h | h <;> omega
      intro v hv
      by_cases hvv : v = v₀
      · subst hvv
        exact hone v hv (fun w hw hwv => hfar w hw (by omega) (by omega) (honly w hw hwv))
      · exact hfar v hv (by omega) (by omega) (honly v hv hvv)
    · have hnm : ∀ v, v < G.n → ∀ p, p < 3 → ¬ (stAl G x ys v p = 2 ∧ stBe G x ys v p = 2) :=
        fun v hv p hp3 h => hm ⟨v, p, hv, hp3, h.1, h.2⟩
      intro v₀ hv₀
      by_contra hodd
      have hodd' : sDeg G x ys v₀ % 2 = 1 := by omega
      have hP0 := parity_P hG hdeg hp hc hv₀
      have hQ0 := parity_Q hG hdeg hp hc hv₀
      have hmu0 : muJ G x ys v₀ = 0 := by
        unfold muJ merged
        rw [if_neg (hnm v₀ hv₀ 0 (by omega)), if_neg (hnm v₀ hv₀ 1 (by omega)),
          if_neg (hnm v₀ hv₀ 2 (by omega))]
      rw [hmu0, Nat.add_zero] at hP0 hQ0
      have hPQ : ∀ t, t ∈ sideP v₀ → t ∈ sideQ v₀ → False := fun t h1 h2 => by
        rw [mem_sideP] at h1; rw [mem_sideQ] at h2; omega
      have hx : x / 15 = v₀ := by
        by_cases h1 : x ∈ sideP v₀
        · exact (mem_sideP.mp h1).1
        by_cases h3 : x ∈ sideQ v₀
        · exact (mem_sideQ.mp h3).1
        exfalso
        by_cases h2 : L ∈ sideP v₀
        · by_cases h4 : L ∈ sideQ v₀
          · exact hPQ L h2 h4
          · rw [if_neg h3, if_neg h4] at hQ0; omega
        · rw [if_neg h1, if_neg h2] at hP0; omega
      have hL15 : L / 15 = v₀ := by
        by_cases h2 : L ∈ sideP v₀
        · exact (mem_sideP.mp h2).1
        by_cases h4 : L ∈ sideQ v₀
        · exact (mem_sideQ.mp h4).1
        exfalso
        by_cases h1 : x ∈ sideP v₀
        · by_cases h3 : x ∈ sideQ v₀
          · exact hPQ x h1 h3
          · rw [if_neg h3, if_neg h4] at hQ0; omega
        · rw [if_neg h1, if_neg h2] at hP0; omega
      have hxL : x / 15 = v₀ ∧ L / 15 = v₀ := ⟨hx, hL15⟩
      exact hodd (hone v₀ hv₀ (fun v hv hvv => hfar v hv (by omega) (by omega) (hnm v hv)))
  -- connectivity
  have hreach : ∀ v, v < G.n → Relation.ReflTransGen (crossJ E) (x / 15) v := by
    intro v hv
    have hne0 : tile (boardJ G) (15 * v) ≠ 0 := tileJ_ne_zero G (by omega)
    have hmem : 15 * v ∈ x :: ys := by
      rcases hp.visits hc hne0 with h | h
      · rw [h]; simp
      · exact List.mem_cons_of_mem _ h
    have := reach_of_walk15 E x ys (fun e he => he) (15 * v) hmem
    rwa [show 15 * v / 15 = v by omega] at this
  have hconn : ∀ u w, u < G.n → w < G.n → Relation.ReflTransGen (crossJ E) u w :=
    fun u w hu hw => (rtg_symm (fun a b h => crossJ_symm h) (hreach u hu)).trans (hreach w hw)
  have hlt : ∀ u w, crossJ E u w → u < G.n ∧ w < G.n := fun u w h =>
    ⟨(crossJ_props hp h).1, (crossJ_props hp h).2.1⟩
  have hsub : ∀ u w, crossJ E u w → G.adj u w = true := fun u w h => (crossJ_props hp h).2.2
  -- every vertex has degree exactly 2 in H
  have hdeg2 : ∀ v, v < G.n → ((Finset.range G.n).filter (crossJ E v)).card = 2 := by
    intro v hv
    have hle : ((Finset.range G.n).filter (crossJ E v)).card ≤ 3 :=
      le_trans (Finset.card_le_card (fun w hw => by
        simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hsub v w hw.2⟩)) (hdeg v hv)
    have hpos : 1 ≤ ((Finset.range G.n).filter (crossJ E v)).card := by
      obtain ⟨w, hw, hwv⟩ : ∃ w, w < G.n ∧ w ≠ v :=
        ⟨if v = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
      rcases Relation.ReflTransGen.cases_head (hconn v w hv hw) with h | ⟨c, hc', -⟩
      · exact absurd h.symm hwv
      · apply Finset.card_pos.mpr
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt v c hc').2, hc'⟩⟩
    have he := heven v hv
    rw [← hcard v] at he
    omega
  obtain ⟨v₁, rest, hnd, hlen, hpath, hspan⟩ :=
    hamH_of_twoRegular (fun a b h => crossJ_symm h) (fun u h => h.1 rfl) hlt hdeg2 hconn
      (by omega)
  exact ⟨v₁, rest, hnd, hlen, fun e he => hsub _ _ (hpath e he), hspan⟩

end TilesProof
