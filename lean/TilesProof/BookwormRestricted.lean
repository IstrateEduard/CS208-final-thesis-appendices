import TilesProof.BookwormExamples

/-!
# Section 8 of `bookworm_in_p.md`: restricted cells

The note's extension: "If some blanks may only take digits from a given set (for example 'no
leading zero'), let the local fillings range over the allowed digits." Here the Section 4 proofs
are redone once for columns of any kind (`Model`): a column is seen by the solver through its
cells (`π`), and it comes with its own local fillings at each level (`L`), which put digits below
`n` at the blanks of that level and `0` elsewhere. The level-`k` question (`Model.Level`), the
machines (`Model.step`, `Model.run`, `Model.reach`) and the algorithm (`Model.decideLevel`) are
those of `Bookworm.lean` with `loc` replaced by `L`, and `Model.decideLevel_iff` is Theorem A0
for every such model (Lemmas 1 to 3 and the outermost quantifier, as in `Bookworm.lean`).

Two models: `plain n` (the cells themselves, with `loc n`) is the original question
(`plain_level`), and `restricted n` has columns carrying a set of allowed digits for each cell
(`RCol`), with local fillings over the allowed digits (`locR`). With every digit allowed it is
the original question again (`restricted_full`), and `restricted_iff` decides it. In
`leading_zero_ex` the kernel checks that "no leading zero" changes an answer.
-/

namespace Bookworm

open Finset

/-- Columns of any kind `κ`: the solver sees their cells (`π`), and their local fillings at each
level (`L`) put digits below `n` at the blanks of that level and `0` at the other cells. -/
structure Model (κ : Type*) (n : ℕ) where
  π : κ → Col
  L : κ → ℕ → Finset Vec
  zero : ∀ col j, ∀ w ∈ L col j, ∀ c, π col c ≠ .blank j → w c = 0
  lt : ∀ col j, ∀ w ∈ L col j, ∀ c, π col c = .blank j → w c < n

namespace Model

variable {κ : Type*} {n : ℕ} (M : Model κ n)

/-- The fillings of the level-`j` blanks: one local filling per column. -/
def fills (j : ℕ) : List κ → Finset (List Vec)
  | [] => {[]}
  | col :: cols => (M.L col j).biUnion (fun w => (fills j cols).image (List.cons w))

def mergeL (j : ℕ) : List κ → List Vec → List Vec → List Vec
  | col :: cols, u :: U, w :: W => upd (M.π col) j u w :: mergeL j cols U W
  | _, _, _ => []

/-- `S_j(U)`, as in `Bookworm.lean`. -/
def S (cols : List κ) : ℕ → List Vec → Prop
  | 0, X => Valid n 0 (cols.map M.π) X
  | j + 1, U => ∃! W, W ∈ M.fills (j + 1) cols ∧ S cols j (M.mergeL (j + 1) cols U W)

/-- The level-`k` question: `∃ v_k ∃! v_{k-1} ... ∃! v_1 : valid`. -/
def Level (k : ℕ) (cols : List κ) : Prop := ∃ V ∈ M.fills k cols, M.S cols (k - 1) V

def step : (j : ℕ) → Q j → κ → Vec → Q j
  | 0, c, _, _ => c
  | 1, g, col, u => fun c1 => cap (∑ w ∈ M.L col 1, ∑ c : Q 0,
      if allows n (M.π col) (upd (M.π col) 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
      then (g c).val else 0)
  | j + 2, g, col, u => fun q1 => cap (∑ w ∈ M.L col (j + 2), ∑ q0 : Q (j + 1),
      if step (j + 1) q0 col (upd (M.π col) (j + 2) u w) = q1 then (g q0).val else 0)

def run (j : ℕ) : Q j → List κ → List Vec → Q j
  | g, col :: cols, x :: X => run j (M.step j g col x) cols X
  | g, _, _ => g

def reach (j : ℕ) : Finset (Q j) → List κ → Finset (Q j)
  | R, [] => R
  | R, col :: cols =>
    reach j (R.biUnion (fun g => (M.L col (j + 1)).image (M.step j g col))) cols

/-- The algorithm of Section 4.4. -/
def decideLevel : ℕ → List κ → Bool
  | 0, _ => false
  | 1, cols => decide (M.run 1 (init 1) cols (cols.map (fun _ => 0)) (init 0) ≠ 0)
  | j + 2, cols => decide (∃ g ∈ M.reach (j + 1) {init (j + 1)} cols, acc (j + 1) g = true)

def T : (j : ℕ) → Q j → κ → Vec → Q j → Prop
  | 0, c, col, x, c' => allows n (M.π col) x (Fin.val (n := 2) c) (Fin.val (n := 2) c')
  | j + 1, g, col, x, g' => M.step (j + 1) g col x = g'

instance T.decidable : (j : ℕ) → (s : Q j) → (col : κ) → (x : Vec) → (s' : Q j) →
    Decidable (M.T j s col x s')
  | 0, s, col, x, s' =>
    inferInstanceAs (Decidable (allows n (M.π col) x (Fin.val (n := 2) s) (Fin.val (n := 2) s')))
  | j + 1, s, col, x, s' => inferInstanceAs (Decidable (M.step (j + 1) s col x = s'))

def Path (j : ℕ) : Q j → List κ → List Vec → Q j → Prop
  | s, [], [], s' => s = s'
  | s, col :: cols, x :: X, s' => ∃ s1, M.T j s col x s1 ∧ Path j s1 cols X s'
  | _, _, _, _ => False

/-- Written digits are digits. -/
def DigOK (cols : List κ) : Prop := ∀ col ∈ cols, ∀ c d, M.π col c = .dig d → d < n

theorem digOK_of_digCheck {cols : List κ} (h : digCheck n (cols.map M.π) = true) :
    M.DigOK cols := fun col hcol c d hc =>
  Bookworm.digOK_of_check h (M.π col) (List.mem_map.2 ⟨col, hcol, rfl⟩) c d hc

section Proofs

open Classical

theorem mem_fills_nil {j : ℕ} {W : List Vec} : W ∈ M.fills j [] ↔ W = [] := by
  simp [fills]

theorem mem_fills_cons {j : ℕ} {col : κ} {cols : List κ} {W : List Vec} :
    W ∈ M.fills j (col :: cols) ↔ ∃ w ∈ M.L col j, ∃ W' ∈ M.fills j cols, W = w :: W' := by
  simp only [fills, mem_biUnion, mem_image]
  constructor
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩

theorem length_of_mem_fills {j : ℕ} :
    ∀ {cols : List κ} {W : List Vec}, W ∈ M.fills j cols → W.length = cols.length
  | [], W, h => by rw [M.mem_fills_nil.1 h]; rfl
  | _ :: _, _, h => by
    obtain ⟨w, -, W', hW', rfl⟩ := M.mem_fills_cons.1 h
    simp [length_of_mem_fills hW']

theorem bnd_of_mem_fills (hn : 0 < n) {j : ℕ} :
    ∀ {cols : List κ} {W : List Vec}, W ∈ M.fills j cols → Bnd n W
  | [], W, h => by rw [M.mem_fills_nil.1 h]; intro x hx; simp at hx
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := M.mem_fills_cons.1 h
    intro x hx c
    rcases List.mem_cons.1 hx with rfl | hx
    · by_cases h' : M.π col c = .blank j
      · exact M.lt col j _ hw c h'
      · rw [M.zero col j _ hw c h']; exact hn
    · exact bnd_of_mem_fills hn hW' x hx c

theorem mergeL_cons (j : ℕ) (col : κ) (cols : List κ) (u : Vec) (U : List Vec) (w : Vec)
    (W : List Vec) :
    M.mergeL j (col :: cols) (u :: U) (w :: W) = upd (M.π col) j u w :: M.mergeL j cols U W :=
  rfl

theorem length_mergeL (j : ℕ) : ∀ (cols : List κ) (U W : List Vec),
    U.length = cols.length → W.length = cols.length → (M.mergeL j cols U W).length = cols.length
  | [], _, _, _, _ => by simp [mergeL]
  | _ :: cols, _ :: U, _ :: W, hU, hW => by
    simp only [M.mergeL_cons, List.length_cons]
    rw [length_mergeL j cols U W (by simpa using hU) (by simpa using hW)]
  | _ :: _, [], _, hU, _ => by simp at hU
  | _ :: _, _ :: _, [], _, hW => by simp at hW

theorem bnd_mergeL (j : ℕ) : ∀ (cols : List κ) (U W : List Vec),
    Bnd n U → Bnd n W → Bnd n (M.mergeL j cols U W)
  | col :: cols, u :: U, w :: W, hU, hW => by
    intro x hx c
    rw [M.mergeL_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [upd]
      split_ifs
      · exact hW w (by simp) c
      · exact hU u (by simp) c
    · exact bnd_mergeL j cols U W (fun y hy => hU y (by simp [hy]))
        (fun y hy => hW y (by simp [hy])) x hx c
  | [], _, _, _, _ => by intro x hx; simp [mergeL] at hx
  | _ :: _, [], _, _, _ => by intro x hx; simp [mergeL] at hx
  | _ :: _, _ :: _, [], _, _ => by intro x hx; simp [mergeL] at hx

theorem mergeL_zero_of_mem_fills {j : ℕ} : ∀ {cols : List κ} {W : List Vec},
    W ∈ M.fills j cols → M.mergeL j cols (cols.map (fun _ => 0)) W = W
  | [], W, h => by rw [M.mem_fills_nil.1 h]; rfl
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := M.mem_fills_cons.1 h
    simp only [List.map_cons, M.mergeL_cons, mergeL_zero_of_mem_fills hW']
    congr 1
    funext c
    simp only [upd]
    split_ifs with hc
    · rfl
    · exact (M.zero col j w hw c hc).symm

/-- Splitting the fillings of `col :: cols` by their first local filling. -/
theorem card_filter_fills_cons {j : ℕ} {col : κ} {cols : List κ} (P : List Vec → Prop)
    [DecidablePred P] :
    ((M.fills j (col :: cols)).filter P).card
      = ∑ w ∈ M.L col j, ((M.fills j cols).filter (fun W => P (w :: W))).card := by
  simp only [fills]
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective]
  · intro w1 _ w2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro W h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨V1, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨V2, _, h⟩, _⟩ := h2
    exact hne (List.cons.inj h).1.symm

theorem T_det (hn : 0 < n) : ∀ {j : ℕ} {s : Q j} {col : κ} {x : Vec} {s1 s2 : Q j},
    M.T j s col x s1 → M.T j s col x s2 → s1 = s2
  | 0, _, _, _, s1, s2, h1, h2 => by
    simp only [T, allows] at h1 h2
    have : n * Fin.val (n := 2) s1 = n * Fin.val (n := 2) s2 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn this)
  | _ + 1, _, _, _, _, _, h1, h2 => by simp only [T] at h1 h2; rw [← h1, ← h2]

theorem step_val (j : ℕ) (g : Q (j + 1)) (col : κ) (u : Vec) (q1 : Q j) :
    ((M.step (j + 1) g col u) q1).val = min 2 (∑ w ∈ M.L col (j + 1), ∑ q0 : Q j,
      if M.T j q0 col (upd (M.π col) (j + 1) u w) q1 then (g q0).val else 0) := by
  cases j <;> rfl

/-! ## Lemmas 1 and 2 -/

noncomputable def cnt (j : ℕ) (q0 : Q j) (cols : List κ) (U : List Vec) (q : Q j) : ℕ :=
  ((M.fills (j + 1) cols).filter (fun W => M.Path j q0 cols (M.mergeL (j + 1) cols U W) q)).card

theorem cnt_nil (j : ℕ) (q0 q : Q j) : M.cnt j q0 [] [] q = if q0 = q then 1 else 0 := by
  by_cases h : q0 = q <;> simp [cnt, fills, mergeL, Path, h]

theorem cnt_cons (hn : 0 < n) (j : ℕ) (q0 : Q j) (col : κ) (cols : List κ) (u : Vec)
    (U : List Vec) (q : Q j) :
    M.cnt j q0 (col :: cols) (u :: U) q = ∑ w ∈ M.L col (j + 1), ∑ s1 : Q j,
      if M.T j q0 col (upd (M.π col) (j + 1) u w) s1 then M.cnt j s1 cols U q else 0 := by
  unfold cnt
  rw [M.card_filter_fills_cons]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [M.mergeL_cons, Path]
  by_cases h : ∃ s1, M.T j q0 col (upd (M.π col) (j + 1) u w) s1
  · obtain ⟨s1, hs1⟩ := h
    rw [Finset.sum_eq_single s1]
    · rw [if_pos hs1]
      refine congrArg Finset.card (Finset.filter_congr (fun W _ => ⟨?_, ?_⟩))
      · rintro ⟨s2, hs2, hp⟩
        rwa [M.T_det hn hs1 hs2]
      · intro hp; exact ⟨s1, hs1, hp⟩
    · intro s2 _ hne
      rw [if_neg]
      intro hs2
      exact hne (M.T_det hn hs1 hs2).symm
    · intro h; exact absurd (Finset.mem_univ s1) h
  · push Not at h
    rw [Finset.sum_eq_zero (fun s1 _ => if_neg (h s1))]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro W _ ⟨s1, hs1, _⟩
    exact h s1 hs1

theorem run_count (hn : 0 < n) (j : ℕ) : ∀ (cols : List κ) (U : List Vec) (g : Q (j + 1))
    (q : Q j), U.length = cols.length →
    ((M.run (j + 1) g cols U) q).val = min 2 (∑ q0 : Q j, (g q0).val * M.cnt j q0 cols U q)
  | [], [], g, q, _ => by
    show (g q).val = _
    rw [Finset.sum_eq_single q]
    · rw [M.cnt_nil, if_pos rfl, mul_one]; have := (g q).isLt; omega
    · intro b _ hb; rw [M.cnt_nil, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  | col :: cols, u :: U, g, q, hl => by
    show ((M.run (j + 1) (M.step (j + 1) g col u) cols U) q).val = _
    rw [run_count hn j cols U _ q (by simpa using hl)]
    simp only [M.step_val]
    rw [cap_sum]
    congr 1
    simp only [M.cnt_cons hn, Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3]
    refine Finset.sum_congr rfl (fun q0 _ => Finset.sum_congr rfl
      (fun w _ => Finset.sum_congr rfl (fun q1 _ => ?_)))
    split_ifs <;> simp [mul_comm]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem run_init (hn : 0 < n) (j : ℕ) (cols : List κ) (U : List Vec) (q : Q j)
    (hl : U.length = cols.length) :
    ((M.run (j + 1) (init (j + 1)) cols U) q).val = min 2 (M.cnt j (init j) cols U q) := by
  rw [M.run_count hn j cols U _ q hl, Finset.sum_eq_single (init j)]
  · rw [init_succ_apply, if_pos rfl]; simp
  · intro b _ hb; rw [init_succ_apply, if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem path0_iff (hn : 0 < n) : ∀ (cols : List κ) (X : List Vec) (c : Q 0), M.DigOK cols →
    Bnd n X → (M.Path 0 c cols X (init 0) ↔ Valid n (Fin.val (n := 2) c) (cols.map M.π) X)
  | [], [], c, _, _ => by
    simp only [Path, Valid, init, List.map_nil]
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  | col :: cols, x :: X, c, hd, hb => by
    simp only [Path, Valid, T, List.map_cons]
    have hd' : M.DigOK cols := fun col' h => hd col' (List.mem_cons_of_mem _ h)
    have hb' : Bnd n X := fun y h => hb y (List.mem_cons_of_mem _ h)
    constructor
    · rintro ⟨s1, ha, hp⟩
      exact ⟨_, ha, (path0_iff hn cols X s1 hd' hb').1 hp⟩
    · rintro ⟨c', ha, hv⟩
      have hcol := hd col List.mem_cons_self
      have hx := hb x List.mem_cons_self
      have h0 := digit_lt hcol hx 0
      have h1 := digit_lt hcol hx 1
      have hc := Fin.isLt (n := 2) c
      have hc' : c' < 2 := by
        unfold allows at ha
        by_contra hcon
        have : n * 2 ≤ n * c' := Nat.mul_le_mul_left n (by omega)
        omega
      exact ⟨(⟨c', hc'⟩ : Fin 2), ha, (path0_iff hn cols X (⟨c', hc'⟩ : Fin 2) hd' hb').2 hv⟩
  | [], _ :: _, _, _, _ => by simp [Path, Valid]
  | _ :: _, [], _, _, _ => by simp [Path, Valid]

theorem path_succ_iff (j : ℕ) : ∀ (cols : List κ) (X : List Vec) (s s' : Q (j + 1)),
    X.length = cols.length → (M.Path (j + 1) s cols X s' ↔ M.run (j + 1) s cols X = s')
  | [], [], s, s', _ => by simp [Path, run]
  | col :: cols, x :: X, s, s', hl => by
    simp only [Path, run, T]
    rw [← path_succ_iff j cols X _ s' (by simpa using hl)]
    constructor
    · rintro ⟨s1, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem lemma2 (hn : 0 < n) (j : ℕ) (cols : List κ) (U : List Vec)
    (hl : U.length = cols.length) (q : Q (j + 1)) :
    ((M.run (j + 2) (init (j + 2)) cols U) q).val
      = min 2 ((M.fills (j + 2) cols).filter
          (fun W => M.run (j + 1) (init (j + 1)) cols (M.mergeL (j + 2) cols U W) = q)).card := by
  rw [M.run_init hn (j + 1) cols U q hl]
  unfold cnt
  congr 2
  apply Finset.filter_congr
  intro W hW
  exact M.path_succ_iff j cols _ _ _ (M.length_mergeL _ _ _ _ hl (M.length_of_mem_fills hW))

/-! ## Lemma 3 and the outermost quantifier -/

theorem lemma3 (hn : 0 < n) {cols : List κ} (hd : M.DigOK cols) :
    ∀ (j : ℕ) (U : List Vec), U.length = cols.length → Bnd n U →
      (acc (j + 1) (M.run (j + 1) (init (j + 1)) cols U) = true ↔ M.S cols (j + 1) U)
  | 0, U, hl, hb => by
    rw [acc_succ_iff]
    have hA : ∑ q ∈ univ.filter (fun q => acc 0 q = true), ((M.run 1 (init 1) cols U) q).val
        = ((M.run 1 (init 1) cols U) (init 0)).val := by
      apply Finset.sum_eq_single (init 0)
      · intro b hb hne
        simp [acc] at hb
        exact absurd hb hne
      · intro h; exfalso; apply h; simp [acc]
    rw [hA, M.run_init hn 0 cols U (init 0) hl]
    have hc : M.cnt 0 (init 0) cols U (init 0)
        = ((M.fills 1 cols).filter
            (fun W => Valid n 0 (cols.map M.π) (M.mergeL 1 cols U W))).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      exact M.path0_iff hn cols _ (init 0) hd
        (M.bnd_mergeL 1 cols U W hb (M.bnd_of_mem_fills hn hW))
    rw [hc]
    show _ ↔ ∃! W, W ∈ M.fills 1 cols ∧ Valid n 0 (cols.map M.π) (M.mergeL 1 cols U W)
    rw [← card_filter_eq_one]
    omega
  | j + 1, U, hl, hb => by
    rw [acc_succ_iff]
    have h1 : ∀ q, ((M.run (j + 1 + 1) (init (j + 1 + 1)) cols U) q).val
        = min 2 ((M.fills (j + 1 + 1) cols).filter
            (fun W => M.run (j + 1) (init (j + 1)) cols (M.mergeL (j + 1 + 1) cols U W) = q)).card :=
      fun q => M.lemma2 hn j cols U hl q
    simp only [h1]
    rw [cap_sum', sum_card_fiber]
    have h2 : (M.fills (j + 1 + 1) cols).filter (fun W => M.run (j + 1) (init (j + 1)) cols
          (M.mergeL (j + 1 + 1) cols U W) ∈ univ.filter (fun q => acc (j + 1) q = true))
        = (M.fills (j + 1 + 1) cols).filter
            (fun W => M.S cols (j + 1) (M.mergeL (j + 1 + 1) cols U W)) := by
      apply Finset.filter_congr
      intro W hW
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact lemma3 hn hd j _ (M.length_mergeL _ _ _ _ hl (M.length_of_mem_fills hW))
        (M.bnd_mergeL _ _ _ _ hb (M.bnd_of_mem_fills hn hW))
    rw [h2]
    show _ ↔ ∃! W, W ∈ M.fills (j + 1 + 1) cols ∧
      M.S cols (j + 1) (M.mergeL (j + 1 + 1) cols U W)
    rw [← card_filter_eq_one]
    omega

theorem mem_reach (j : ℕ) : ∀ (cols : List κ) (R : Finset (Q j)) (g : Q j),
    g ∈ M.reach j R cols ↔ ∃ g0 ∈ R, ∃ V ∈ M.fills (j + 1) cols, M.run j g0 cols V = g
  | [], R, g => by simp [reach, fills, run]
  | col :: cols, R, g => by
    rw [reach, mem_reach j cols]
    constructor
    · rintro ⟨g1, hg1, V', hV', rfl⟩
      simp only [mem_biUnion, mem_image] at hg1
      obtain ⟨g0, hg0, u, hu, rfl⟩ := hg1
      exact ⟨g0, hg0, u :: V', M.mem_fills_cons.2 ⟨u, hu, V', hV', rfl⟩, rfl⟩
    · rintro ⟨g0, hg0, V, hV, rfl⟩
      obtain ⟨u, hu, V', hV', rfl⟩ := M.mem_fills_cons.1 hV
      exact ⟨M.step j g0 col u, mem_biUnion.2 ⟨g0, hg0, mem_image.2 ⟨u, hu, rfl⟩⟩, V', hV', rfl⟩

/-- **Theorem A0 for every model of columns**: for every `k ≥ 1` the algorithm answers the
level-`k` question. -/
theorem decideLevel_iff (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List κ) (hd : M.DigOK cols) :
    M.decideLevel k cols = true ↔ M.Level k cols := by
  match k, hk with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    show decide _ = true ↔ ∃ V ∈ M.fills 1 cols, Valid n 0 (cols.map M.π) V
    rw [decide_eq_true_iff, ne_eq, Fin.ext_iff]
    have hl : (cols.map (fun _ => (0 : Vec))).length = cols.length := by simp
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, M.run_init hn 0 cols _ (init 0) hl]
    have hc : M.cnt 0 (init 0) cols (cols.map (fun _ => 0)) (init 0)
        = ((M.fills 1 cols).filter (fun W => Valid n 0 (cols.map M.π) W)).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      rw [M.mergeL_zero_of_mem_fills hW]
      exact M.path0_iff hn cols W (init 0) hd (M.bnd_of_mem_fills hn hW)
    rw [hc]
    constructor
    · intro h
      obtain ⟨V, hV⟩ := Finset.card_pos.1 (by omega :
        0 < ((M.fills 1 cols).filter (fun W => Valid n 0 (cols.map M.π) W)).card)
      exact ⟨V, (Finset.mem_filter.1 hV).1, (Finset.mem_filter.1 hV).2⟩
    · rintro ⟨V, hV, hv⟩
      have : 0 < ((M.fills 1 cols).filter (fun W => Valid n 0 (cols.map M.π) W)).card :=
        Finset.card_pos.2 ⟨V, Finset.mem_filter.2 ⟨hV, hv⟩⟩
      omega
  | j + 2, _ =>
    show decide _ = true ↔ ∃ V ∈ M.fills (j + 2) cols, M.S cols (j + 1) V
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨g, hg, hacc⟩
      obtain ⟨g0, hg0, V, hV, rfl⟩ := (M.mem_reach (j + 1) cols _ g).1 hg
      rw [Finset.mem_singleton] at hg0
      subst hg0
      exact ⟨V, hV, (M.lemma3 hn hd j V (M.length_of_mem_fills hV)
        (M.bnd_of_mem_fills hn hV)).1 hacc⟩
    · rintro ⟨V, hV, hS⟩
      exact ⟨_, (M.mem_reach (j + 1) cols _ _).2 ⟨init (j + 1), Finset.mem_singleton_self _, V,
        hV, rfl⟩, (M.lemma3 hn hd j V (M.length_of_mem_fills hV) (M.bnd_of_mem_fills hn hV)).2 hS⟩

end Proofs

/-! ## Models with the same cells and local fillings ask the same question -/

section Map

variable {κ' : Type*} (M' : Model κ' n) (f : κ → κ') (hπ : ∀ col, M'.π (f col) = M.π col)
  (hL : ∀ col j, M'.L (f col) j = M.L col j)
include hπ hL

theorem fills_map (j : ℕ) : ∀ cols : List κ, M'.fills j (cols.map f) = M.fills j cols
  | [] => rfl
  | col :: cols => by
    show (M'.L (f col) j).biUnion (fun w => (M'.fills j (cols.map f)).image (List.cons w)) =
      (M.L col j).biUnion (fun w => (M.fills j cols).image (List.cons w))
    rw [hL, fills_map j cols]

theorem mergeL_map (j : ℕ) : ∀ (cols : List κ) (U W : List Vec),
    M'.mergeL j (cols.map f) U W = M.mergeL j cols U W
  | col :: cols, u :: U, w :: W => by
    show upd (M'.π (f col)) j u w :: M'.mergeL j (cols.map f) U W =
      upd (M.π col) j u w :: M.mergeL j cols U W
    rw [hπ, mergeL_map j cols U W]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem S_map (cols : List κ) : ∀ (j : ℕ) (U : List Vec),
    M'.S (cols.map f) j U ↔ M.S cols j U
  | 0, U => by
    show Valid n 0 ((cols.map f).map M'.π) U ↔ Valid n 0 (cols.map M.π) U
    rw [List.map_map]
    have : M'.π ∘ f = M.π := funext hπ
    rw [this]
  | j + 1, U => by
    show (∃! W, W ∈ M'.fills (j + 1) (cols.map f) ∧
        M'.S (cols.map f) j (M'.mergeL (j + 1) (cols.map f) U W)) ↔
      ∃! W, W ∈ M.fills (j + 1) cols ∧ M.S cols j (M.mergeL (j + 1) cols U W)
    simp only [M.fills_map M' f hπ hL, M.mergeL_map M' f hπ hL, S_map cols j]

theorem level_map (k : ℕ) (cols : List κ) : M'.Level k (cols.map f) ↔ M.Level k cols := by
  show (∃ V ∈ M'.fills k (cols.map f), M'.S (cols.map f) (k - 1) V) ↔
    ∃ V ∈ M.fills k cols, M.S cols (k - 1) V
  simp only [M.fills_map M' f hπ hL, M.S_map M' f hπ hL]

end Map

end Model

/-! ## The original question is a model -/

/-- The original columns, with `loc n`. -/
def plain (n : ℕ) : Model Col n where
  π := id
  L := loc n
  zero := fun _ _ _ hw c hc => ((mem_loc.1 hw) c).2 hc
  lt := fun _ _ _ hw c hc => ((mem_loc.1 hw) c).1 hc

theorem plain_fills {n : ℕ} (j : ℕ) : ∀ cols : List Col, (plain n).fills j cols = fills n j cols
  | [] => rfl
  | col :: cols => by
    show (loc n col j).biUnion (fun w => ((plain n).fills j cols).image (List.cons w)) = _
    rw [plain_fills j cols]
    rfl

theorem plain_mergeL {n : ℕ} (j : ℕ) : ∀ (cols : List Col) (U W : List Vec),
    (plain n).mergeL j cols U W = mergeL j cols U W
  | col :: cols, u :: U, w :: W => by
    show upd col j u w :: (plain n).mergeL j cols U W = upd col j u w :: mergeL j cols U W
    rw [plain_mergeL j cols U W]
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem plain_S {n : ℕ} (cols : List Col) : ∀ (j : ℕ) (U : List Vec),
    (plain n).S cols j U ↔ S n cols j U
  | 0, U => by
    show Valid n 0 (cols.map id) U ↔ Valid n 0 cols U
    rw [List.map_id]
  | j + 1, U => by
    show (∃! W, W ∈ (plain n).fills (j + 1) cols ∧
        (plain n).S cols j ((plain n).mergeL (j + 1) cols U W)) ↔
      ∃! W, W ∈ fills n (j + 1) cols ∧ S n cols j (mergeL (j + 1) cols U W)
    simp only [plain_fills, plain_mergeL, plain_S cols j]

/-- The model `plain n` asks the original question. -/
theorem plain_level {n : ℕ} (k : ℕ) (cols : List Col) : (plain n).Level k cols ↔ Level n k cols := by
  show (∃ V ∈ (plain n).fills k cols, (plain n).S cols (k - 1) V) ↔
    ∃ V ∈ fills n k cols, S n cols (k - 1) V
  simp only [plain_fills, plain_S]

/-! ## Restricted cells -/

/-- A column with restricted cells: its cells, and for each cell the digits it may take (read
only at blanks). -/
abbrev RCol := Col × (Fin 3 → Finset ℕ)

/-- The local fillings at level `j`: an allowed digit below `n` at every blank of level `j`, `0`
at the other cells. -/
def locR (n : ℕ) (rc : RCol) (j : ℕ) : Finset Vec :=
  Fintype.piFinset (fun c => if rc.1 c = .blank j then (range n).filter (· ∈ rc.2 c) else {0})

theorem mem_locR {n : ℕ} {rc : RCol} {j : ℕ} {w : Vec} :
    w ∈ locR n rc j ↔ ∀ c, (rc.1 c = .blank j → w c < n ∧ w c ∈ rc.2 c) ∧
      (rc.1 c ≠ .blank j → w c = 0) := by
  simp only [locR, Fintype.mem_piFinset]
  refine forall_congr' (fun c => ?_)
  by_cases h : rc.1 c = .blank j <;> simp [h]

/-- The model of restricted cells. -/
def restricted (n : ℕ) : Model RCol n where
  π := Prod.fst
  L := locR n
  zero := fun _ _ _ hw c hc => (mem_locR.1 hw c).2 hc
  lt := fun _ _ _ hw c hc => ((mem_locR.1 hw c).1 hc).1

/-- **Restricted cells** (Section 8 of the note): the algorithm of Section 4 with the local
fillings ranging over the allowed digits answers the level-`k` question in which every blank
takes an allowed digit, for every `k ≥ 1`. -/
theorem restricted_iff {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List RCol)
    (hd : (restricted n).DigOK cols) :
    (restricted n).decideLevel k cols = true ↔ (restricted n).Level k cols :=
  (restricted n).decideLevel_iff hn k hk cols hd

theorem locR_full (n : ℕ) (col : Col) (j : ℕ) : locR n (col, fun _ => range n) j = loc n col j := by
  ext w
  rw [mem_locR, mem_loc]
  refine forall_congr' (fun c => ?_)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => (h1 h).1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => ⟨h1 h, mem_range.2 (h1 h)⟩, h2⟩

/-- With every digit allowed, restricted cells ask the original question. -/
theorem restricted_full {n : ℕ} (k : ℕ) (cols : List Col) :
    (restricted n).Level k (cols.map (fun col => (col, fun _ => range n))) ↔ Level n k cols := by
  rw [(plain n).level_map (restricted n) (fun col => (col, fun _ => range n)) (fun _ => rfl)
    (fun col j => locR_full n col j)]
  exact plain_level k cols

/-- "No leading zero" changes an answer. `X_ + 1 = 1_` in base 10 (`X` of level 2, the other
blanks of level 1): with `X = 0` exactly one filling is valid (`09 + 1 = 10`), so the level-2
answer is "yes"; but if `X`, a leading digit, may not be `0`, then `X = 1` leaves nine valid
fillings and every other `X` none, so the answer is "no". -/
theorem leading_zero_ex :
    Puzzle 10 2 [![.blank 1, .dig 1, .blank 1], ![.blank 2, .dig 0, .dig 1]] (.dig 0) ∧
    ¬ (restricted 10).Level 2 [(![.blank 1, .dig 1, .blank 1], fun _ => range 10),
        (![.blank 2, .dig 0, .dig 1], ![(range 10).erase 0, range 10, range 10]),
        (boundary (.dig 0), fun _ => range 10)] := by
  constructor
  · rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
    decide +kernel
  · rw [← (restricted 10).decideLevel_iff (by omega) 2 (by omega) _
      ((restricted 10).digOK_of_digCheck (by decide +kernel))]
    decide +kernel

end Bookworm
