import TilesProof.BookwormExamples

/-!
# Section 8 of `bookworm_in_p.md`: "exactly `c`" in place of "exactly one"

The level-`k` question with the quantifier `∃^{=c}` ("exactly `c` fillings") in place of `∃!`:
`∃ v_k ∃^{=c} v_{k-1} ... ∃^{=c} v_1 : the filling is valid` (`PuzzleC`; for `c = 1` it is the
original question, `puzzleC_one`). The machines of Section 4 with counters capped at `c + 1`
in place of `2`, and acceptance "the count is `c`" in place of "the count is 1", decide it, for
every `c`, every `k ≥ 1` and every base `n ≥ 2` (`puzzleC_iff`). The paper's Open Question 1
mentions "exactly two"; the note states this extension in Section 8 without a written proof.
The proofs follow those of `Bookworm.lean` with the cap as a parameter. The running time is not
formalized.
-/

namespace Bookworm

open Finset

/-- "Exactly `c` objects satisfy `P`". -/
def ExactlyC {α : Type*} (c : ℕ) (P : α → Prop) : Prop :=
  ∃ A : Finset α, A.card = c ∧ ∀ a, a ∈ A ↔ P a

/-- `∃^{=c} v_j ... ∃^{=c} v_1 : the filling is valid`, the blanks of the levels above `j`
being filled by `U`. -/
def SC (n c : ℕ) (cols : List Col) : ℕ → List Vec → Prop
  | 0, X => Valid n 0 cols X
  | j + 1, U => ExactlyC c (fun W => W ∈ fills n (j + 1) cols ∧ SC n c cols j (mergeL (j + 1) cols U W))

/-- The level-`k` question with "exactly `c`" (boundary column included). -/
def LevelC (n c k : ℕ) (cols : List Col) : Prop := ∃ V ∈ fills n k cols, SC n c cols (k - 1) V

/-- The level-`k` question with "exactly `c`" for an instance with top cell `t`. -/
def PuzzleC (n c k : ℕ) (cols : List Col) (t : Cell) : Prop :=
  LevelC n c k (cols ++ [boundary t])

/-- State sets with counters in `{0, ..., c + 1}`. -/
def QC (c : ℕ) : ℕ → Type
  | 0 => Fin 2
  | j + 1 => QC c j → Fin (c + 2)

def QC.inst (c : ℕ) : (j : ℕ) → Fintype (QC c j) × DecidableEq (QC c j)
  | 0 => (inferInstanceAs (Fintype (Fin 2)), inferInstanceAs (DecidableEq (Fin 2)))
  | j + 1 =>
    letI : Fintype (QC c j) := (QC.inst c j).1
    letI : DecidableEq (QC c j) := (QC.inst c j).2
    (inferInstanceAs (Fintype (QC c j → Fin (c + 2))),
      inferInstanceAs (DecidableEq (QC c j → Fin (c + 2))))

instance QC.fintype (c j : ℕ) : Fintype (QC c j) := (QC.inst c j).1
instance QC.decEq (c j : ℕ) : DecidableEq (QC c j) := (QC.inst c j).2

/-- `capC c x = min (c + 1) x`. -/
def capC (c x : ℕ) : Fin (c + 2) := ⟨min (c + 1) x, by omega⟩

def initC (c : ℕ) : (j : ℕ) → QC c j
  | 0 => (0 : Fin 2)
  | j + 1 => fun q => if q = initC c j then 1 else 0

/-- Accepting states: carry `0`, then "exactly `c` ways to reach an accepting state". -/
def accC (c : ℕ) : (j : ℕ) → QC c j → Bool
  | 0, q => decide (q = initC c 0)
  | j + 1, g => decide (min (c + 1) (∑ q ∈ univ.filter (fun q => accC c j q = true), (g q).val) = c)

def stepC (n c : ℕ) : (j : ℕ) → QC c j → Col → Vec → QC c j
  | 0, q, _, _ => q
  | 1, g, col, u => fun c1 => capC c (∑ w ∈ loc n col 1, ∑ q : QC c 0,
      if allows n col (upd col 1 u w) (Fin.val (n := 2) q) (Fin.val (n := 2) c1)
      then (g q).val else 0)
  | j + 2, g, col, u => fun q1 => capC c (∑ w ∈ loc n col (j + 2), ∑ q0 : QC c (j + 1),
      if stepC n c (j + 1) q0 col (upd col (j + 2) u w) = q1 then (g q0).val else 0)

def runC (n c j : ℕ) : QC c j → List Col → List Vec → QC c j
  | g, col :: cols, x :: X => runC n c j (stepC n c j g col x) cols X
  | g, _, _ => g

def reachC (n c j : ℕ) : Finset (QC c j) → List Col → Finset (QC c j)
  | R, [] => R
  | R, col :: cols =>
    reachC n c j (R.biUnion (fun g => (loc n col (j + 1)).image (stepC n c j g col))) cols

/-- The algorithm of Section 4.4 with "exactly `c`". -/
def decideLevelC (n c : ℕ) : ℕ → List Col → Bool
  | 0, _ => false
  | 1, cols => decide (runC n c 1 (initC c 1) cols (cols.map (fun _ => 0)) (initC c 0) ≠ 0)
  | j + 2, cols =>
    decide (∃ g ∈ reachC n c (j + 1) {initC c (j + 1)} cols, accC c (j + 1) g = true)

def TC (n c : ℕ) : (j : ℕ) → QC c j → Col → Vec → QC c j → Prop
  | 0, q, col, x, q' => allows n col x (Fin.val (n := 2) q) (Fin.val (n := 2) q')
  | j + 1, g, col, x, g' => stepC n c (j + 1) g col x = g'

instance TC.decidable (n c : ℕ) : (j : ℕ) → (s : QC c j) → (col : Col) → (x : Vec) →
    (s' : QC c j) → Decidable (TC n c j s col x s')
  | 0, s, col, x, s' =>
    inferInstanceAs (Decidable (allows n col x (Fin.val (n := 2) s) (Fin.val (n := 2) s')))
  | j + 1, s, col, x, s' => inferInstanceAs (Decidable (stepC n c (j + 1) s col x = s'))

def PathC (n c j : ℕ) : QC c j → List Col → List Vec → QC c j → Prop
  | s, [], [], s' => s = s'
  | s, col :: cols, x :: X, s' => ∃ s1, TC n c j s col x s1 ∧ PathC n c j s1 cols X s'
  | _, _, _, _ => False

section Proofs

open Classical

variable {n c : ℕ}

theorem cap_sumC {ι : Type*} (C : ℕ) (s : Finset ι) (a b : ι → ℕ) :
    min C (∑ i ∈ s, min C (a i) * b i) = min C (∑ i ∈ s, a i * b i) := by
  by_cases h : ∃ i ∈ s, C ≤ a i ∧ 1 ≤ b i
  · obtain ⟨i, hi, ha, hb⟩ := h
    have e : min C (a i) = C := by omega
    have h1 : C ≤ ∑ i ∈ s, min C (a i) * b i :=
      le_trans (by rw [e]; exact Nat.le_mul_of_pos_right C hb)
        (Finset.single_le_sum (f := fun i => min C (a i) * b i) (fun _ _ => Nat.zero_le _) hi)
    have h2 : C ≤ ∑ i ∈ s, a i * b i :=
      le_trans (le_trans ha (Nat.le_mul_of_pos_right (a i) hb))
        (Finset.single_le_sum (f := fun i => a i * b i) (fun _ _ => Nat.zero_le _) hi)
    omega
  · push Not at h
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases ha : a i < C
    · rw [min_eq_right (by omega)]
    · have hb : b i = 0 := by have := h i hi (by omega); omega
      simp [hb]

theorem cap_sumC' {ι : Type*} (C : ℕ) (s : Finset ι) (a : ι → ℕ) :
    min C (∑ i ∈ s, min C (a i)) = min C (∑ i ∈ s, a i) := by
  have := cap_sumC C s a (fun _ => 1)
  simpa using this

/-- "Exactly `c`" as a count. -/
theorem card_filter_eq_iff {α : Type*} (F : Finset α) (P : α → Prop) [DecidablePred P] (c : ℕ) :
    (F.filter P).card = c ↔ ExactlyC c (fun W => W ∈ F ∧ P W) := by
  constructor
  · intro h
    exact ⟨F.filter P, h, fun a => Finset.mem_filter⟩
  · rintro ⟨A, hA, hiff⟩
    have : A = F.filter P := Finset.ext (fun a => by rw [hiff, Finset.mem_filter])
    rw [← this, hA]

theorem TC_det (hn : 0 < n) : ∀ {j : ℕ} {s : QC c j} {col : Col} {x : Vec} {s1 s2 : QC c j},
    TC n c j s col x s1 → TC n c j s col x s2 → s1 = s2
  | 0, _, _, _, s1, s2, h1, h2 => by
    simp only [TC, allows] at h1 h2
    have : n * Fin.val (n := 2) s1 = n * Fin.val (n := 2) s2 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn this)
  | _ + 1, _, _, _, _, _, h1, h2 => by simp only [TC] at h1 h2; rw [← h1, ← h2]

theorem stepC_val (j : ℕ) (g : QC c (j + 1)) (col : Col) (u : Vec) (q1 : QC c j) :
    ((stepC n c (j + 1) g col u) q1).val = min (c + 1) (∑ w ∈ loc n col (j + 1), ∑ q0 : QC c j,
      if TC n c j q0 col (upd col (j + 1) u w) q1 then (g q0).val else 0) := by
  cases j <;> rfl

/-- The number of fillings of the level-`(j+1)` blanks that lead the level-`j` transitions from
`q0` to `q`. -/
noncomputable def cntC (n c j : ℕ) (q0 : QC c j) (cols : List Col) (U : List Vec) (q : QC c j) :
    ℕ :=
  ((fills n (j + 1) cols).filter (fun W => PathC n c j q0 cols (mergeL (j + 1) cols U W) q)).card

theorem cntC_nil (j : ℕ) (q0 q : QC c j) : cntC n c j q0 [] [] q = if q0 = q then 1 else 0 := by
  by_cases h : q0 = q <;> simp [cntC, fills, mergeL, PathC, h]

theorem cntC_cons (hn : 0 < n) (j : ℕ) (q0 : QC c j) (col : Col) (cols : List Col) (u : Vec)
    (U : List Vec) (q : QC c j) :
    cntC n c j q0 (col :: cols) (u :: U) q = ∑ w ∈ loc n col (j + 1), ∑ s1 : QC c j,
      if TC n c j q0 col (upd col (j + 1) u w) s1 then cntC n c j s1 cols U q else 0 := by
  unfold cntC
  rw [card_filter_fills_cons]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [mergeL_cons, PathC]
  by_cases h : ∃ s1, TC n c j q0 col (upd col (j + 1) u w) s1
  · obtain ⟨s1, hs1⟩ := h
    rw [Finset.sum_eq_single s1]
    · rw [if_pos hs1]
      refine congrArg Finset.card (Finset.filter_congr (fun W _ => ⟨?_, ?_⟩))
      · rintro ⟨s2, hs2, hp⟩
        rwa [TC_det hn hs1 hs2]
      · intro hp; exact ⟨s1, hs1, hp⟩
    · intro s2 _ hne
      rw [if_neg]
      intro hs2
      exact hne (TC_det hn hs1 hs2).symm
    · intro h; exact absurd (Finset.mem_univ s1) h
  · push Not at h
    rw [Finset.sum_eq_zero (fun s1 _ => if_neg (h s1))]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro W _ ⟨s1, hs1, _⟩
    exact h s1 hs1

/-- The counting lemma (Lemmas 1 and 2 with the cap `c + 1`). -/
theorem runC_count (hn : 0 < n) (j : ℕ) : ∀ (cols : List Col) (U : List Vec) (g : QC c (j + 1))
    (q : QC c j), U.length = cols.length →
    ((runC n c (j + 1) g cols U) q).val =
      min (c + 1) (∑ q0 : QC c j, (g q0).val * cntC n c j q0 cols U q)
  | [], [], g, q, _ => by
    show (g q).val = _
    rw [Finset.sum_eq_single q]
    · rw [cntC_nil, if_pos rfl, mul_one]; have := (g q).isLt; omega
    · intro b _ hb; rw [cntC_nil, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  | col :: cols, u :: U, g, q, hl => by
    show ((runC n c (j + 1) (stepC n c (j + 1) g col u) cols U) q).val = _
    rw [runC_count hn j cols U _ q (by simpa using hl)]
    simp only [stepC_val]
    rw [cap_sumC]
    congr 1
    simp only [cntC_cons hn, Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3]
    refine Finset.sum_congr rfl (fun q0 _ => Finset.sum_congr rfl
      (fun w _ => Finset.sum_congr rfl (fun q1 _ => ?_)))
    split_ifs <;> simp [mul_comm]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem initC_succ_apply (j : ℕ) (q : QC c j) :
    initC c (j + 1) q = if q = initC c j then 1 else 0 := rfl

theorem runC_init (hn : 0 < n) (j : ℕ) (cols : List Col) (U : List Vec) (q : QC c j)
    (hl : U.length = cols.length) :
    ((runC n c (j + 1) (initC c (j + 1)) cols U) q).val = min (c + 1) (cntC n c j (initC c j) cols U q) := by
  rw [runC_count hn j cols U _ q hl, Finset.sum_eq_single (initC c j)]
  · rw [initC_succ_apply, if_pos rfl]; simp
  · intro b _ hb; rw [initC_succ_apply, if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pathC0_iff (hn : 0 < n) : ∀ (cols : List Col) (X : List Vec) (q : QC c 0), DigOK n cols →
    Bnd n X → (PathC n c 0 q cols X (initC c 0) ↔ Valid n (Fin.val (n := 2) q) cols X)
  | [], [], q, _, _ => by
    simp only [PathC, Valid, initC]
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  | col :: cols, x :: X, q, hd, hb => by
    simp only [PathC, Valid, TC]
    have hd' : DigOK n cols := fun col' h => hd col' (List.mem_cons_of_mem _ h)
    have hb' : Bnd n X := fun y h => hb y (List.mem_cons_of_mem _ h)
    constructor
    · rintro ⟨s1, ha, hp⟩
      exact ⟨_, ha, (pathC0_iff hn cols X s1 hd' hb').1 hp⟩
    · rintro ⟨c', ha, hv⟩
      have hcol := hd col List.mem_cons_self
      have hx := hb x List.mem_cons_self
      have h0 := digit_lt hcol hx 0
      have h1 := digit_lt hcol hx 1
      have hc := Fin.isLt (n := 2) q
      have hc' : c' < 2 := by
        unfold allows at ha
        by_contra hcon
        have : n * 2 ≤ n * c' := Nat.mul_le_mul_left n (by omega)
        omega
      exact ⟨(⟨c', hc'⟩ : Fin 2), ha, (pathC0_iff hn cols X (⟨c', hc'⟩ : Fin 2) hd' hb').2 hv⟩
  | [], _ :: _, _, _, _ => by simp [PathC, Valid]
  | _ :: _, [], _, _, _ => by simp [PathC, Valid]

theorem pathC_succ_iff (j : ℕ) : ∀ (cols : List Col) (X : List Vec) (s s' : QC c (j + 1)),
    X.length = cols.length → (PathC n c (j + 1) s cols X s' ↔ runC n c (j + 1) s cols X = s')
  | [], [], s, s', _ => by simp [PathC, runC]
  | col :: cols, x :: X, s, s', hl => by
    simp only [PathC, runC, TC]
    rw [← pathC_succ_iff j cols X _ s' (by simpa using hl)]
    constructor
    · rintro ⟨s1, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem lemma2C (hn : 0 < n) (j : ℕ) (cols : List Col) (U : List Vec)
    (hl : U.length = cols.length) (q : QC c (j + 1)) :
    ((runC n c (j + 2) (initC c (j + 2)) cols U) q).val
      = min (c + 1) ((fills n (j + 2) cols).filter
          (fun W => runC n c (j + 1) (initC c (j + 1)) cols (mergeL (j + 2) cols U W) = q)).card := by
  rw [runC_init hn (j + 1) cols U q hl]
  unfold cntC
  congr 2
  apply Finset.filter_congr
  intro W hW
  exact pathC_succ_iff j cols _ _ _ (length_mergeL _ _ _ _ hl (length_of_mem_fills hW))

theorem accC_succ_iff (j : ℕ) (g : QC c (j + 1)) :
    accC c (j + 1) g = true ↔
      min (c + 1) (∑ q ∈ univ.filter (fun q => accC c j q = true), (g q).val) = c := by
  simp [accC]

/-- **Lemma 3 with "exactly `c`"**: `run_j(U, m+1) ∈ Acc_j ↔ S_j(U)`, for every `j ≥ 1`. -/
theorem lemma3C (hn : 0 < n) {cols : List Col} (hd : DigOK n cols) :
    ∀ (j : ℕ) (U : List Vec), U.length = cols.length → Bnd n U →
      (accC c (j + 1) (runC n c (j + 1) (initC c (j + 1)) cols U) = true ↔ SC n c cols (j + 1) U)
  | 0, U, hl, hb => by
    rw [accC_succ_iff]
    have hA : ∑ q ∈ univ.filter (fun q => accC c 0 q = true),
        ((runC n c 1 (initC c 1) cols U) q).val
        = ((runC n c 1 (initC c 1) cols U) (initC c 0)).val := by
      apply Finset.sum_eq_single (initC c 0)
      · intro b hb hne
        simp [accC] at hb
        exact absurd hb hne
      · intro h; exfalso; apply h; simp [accC]
    rw [hA, runC_init hn 0 cols U (initC c 0) hl]
    have hcnt : cntC n c 0 (initC c 0) cols U (initC c 0)
        = ((fills n 1 cols).filter (fun W => Valid n 0 cols (mergeL 1 cols U W))).card := by
      unfold cntC
      congr 1
      apply Finset.filter_congr
      intro W hW
      exact pathC0_iff hn cols _ (initC c 0) hd (bnd_mergeL 1 cols U W hb (bnd_of_mem_fills hn hW))
    rw [hcnt]
    show _ ↔ ExactlyC c (fun W => W ∈ fills n 1 cols ∧ Valid n 0 cols (mergeL 1 cols U W))
    rw [← card_filter_eq_iff]
    omega
  | j + 1, U, hl, hb => by
    rw [accC_succ_iff]
    have h1 : ∀ q, ((runC n c (j + 1 + 1) (initC c (j + 1 + 1)) cols U) q).val
        = min (c + 1) ((fills n (j + 1 + 1) cols).filter
            (fun W => runC n c (j + 1) (initC c (j + 1)) cols (mergeL (j + 1 + 1) cols U W) = q)).card :=
      fun q => lemma2C hn j cols U hl q
    simp only [h1]
    rw [cap_sumC', sum_card_fiber]
    have h2 : (fills n (j + 1 + 1) cols).filter (fun W => runC n c (j + 1) (initC c (j + 1)) cols
          (mergeL (j + 1 + 1) cols U W) ∈ univ.filter (fun q => accC c (j + 1) q = true))
        = (fills n (j + 1 + 1) cols).filter
            (fun W => SC n c cols (j + 1) (mergeL (j + 1 + 1) cols U W)) := by
      apply Finset.filter_congr
      intro W hW
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact lemma3C hn hd j _ (length_mergeL _ _ _ _ hl (length_of_mem_fills hW))
        (bnd_mergeL _ _ _ _ hb (bnd_of_mem_fills hn hW))
    rw [h2]
    show _ ↔ ExactlyC c (fun W => W ∈ fills n (j + 1 + 1) cols ∧
      SC n c cols (j + 1) (mergeL (j + 1 + 1) cols U W))
    rw [← card_filter_eq_iff]
    omega

theorem mem_reachC (j : ℕ) : ∀ (cols : List Col) (R : Finset (QC c j)) (g : QC c j),
    g ∈ reachC n c j R cols ↔ ∃ g0 ∈ R, ∃ V ∈ fills n (j + 1) cols, runC n c j g0 cols V = g
  | [], R, g => by simp [reachC, fills, runC]
  | col :: cols, R, g => by
    rw [reachC, mem_reachC j cols]
    constructor
    · rintro ⟨g1, hg1, V', hV', rfl⟩
      simp only [mem_biUnion, mem_image] at hg1
      obtain ⟨g0, hg0, u, hu, rfl⟩ := hg1
      exact ⟨g0, hg0, u :: V', mem_fills_cons.2 ⟨u, hu, V', hV', rfl⟩, rfl⟩
    · rintro ⟨g0, hg0, V, hV, rfl⟩
      obtain ⟨u, hu, V', hV', rfl⟩ := mem_fills_cons.1 hV
      exact ⟨stepC n c j g0 col u, mem_biUnion.2 ⟨g0, hg0, mem_image.2 ⟨u, hu, rfl⟩⟩, V', hV', rfl⟩

/-- **Section 8, "exactly `c`"**: for every `c` and every `k ≥ 1` the algorithm with counters
capped at `c + 1` answers the level-`k` question with "exactly `c`". -/
theorem decideLevelC_iff (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (hd : DigOK n cols) :
    decideLevelC n c k cols = true ↔ LevelC n c k cols := by
  match k, hk with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    show decide _ = true ↔ ∃ V ∈ fills n 1 cols, Valid n 0 cols V
    rw [decide_eq_true_iff, ne_eq, Fin.ext_iff]
    have hl : (cols.map (fun _ => (0 : Vec))).length = cols.length := by simp
    rw [show ((0 : Fin (c + 2)) : ℕ) = 0 from rfl, runC_init hn 0 cols _ (initC c 0) hl]
    have hcnt : cntC n c 0 (initC c 0) cols (cols.map (fun _ => 0)) (initC c 0)
        = ((fills n 1 cols).filter (fun W => Valid n 0 cols W)).card := by
      unfold cntC
      congr 1
      apply Finset.filter_congr
      intro W hW
      rw [mergeL_zero_of_mem_fills hW]
      exact pathC0_iff hn cols W (initC c 0) hd (bnd_of_mem_fills hn hW)
    rw [hcnt]
    constructor
    · intro h
      obtain ⟨V, hV⟩ := Finset.card_pos.1 (by omega :
        0 < ((fills n 1 cols).filter (fun W => Valid n 0 cols W)).card)
      exact ⟨V, (Finset.mem_filter.1 hV).1, (Finset.mem_filter.1 hV).2⟩
    · rintro ⟨V, hV, hv⟩
      have : 0 < ((fills n 1 cols).filter (fun W => Valid n 0 cols W)).card :=
        Finset.card_pos.2 ⟨V, Finset.mem_filter.2 ⟨hV, hv⟩⟩
      omega
  | j + 2, _ =>
    show decide _ = true ↔ ∃ V ∈ fills n (j + 2) cols, SC n c cols (j + 1) V
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨g, hg, hacc⟩
      obtain ⟨g0, hg0, V, hV, rfl⟩ := (mem_reachC (j + 1) cols _ g).1 hg
      rw [Finset.mem_singleton] at hg0
      subst hg0
      exact ⟨V, hV, (lemma3C hn hd j V (length_of_mem_fills hV) (bnd_of_mem_fills hn hV)).1 hacc⟩
    · rintro ⟨V, hV, hS⟩
      exact ⟨_, (mem_reachC (j + 1) cols _ _).2 ⟨initC c (j + 1), Finset.mem_singleton_self _, V,
        hV, rfl⟩, (lemma3C hn hd j V (length_of_mem_fills hV) (bnd_of_mem_fills hn hV)).2 hS⟩

/-- **Correctness for instances**, with "exactly `c`". -/
theorem puzzleC_iff (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (t : Cell)
    (hd : DigOK n cols) (ht : ∀ d, t = .dig d → d < n) :
    decideLevelC n c k (cols ++ [boundary t]) = true ↔ PuzzleC n c k cols t := by
  refine decideLevelC_iff (by omega) k hk _ ?_
  intro col hcol c' d hc
  rcases List.mem_append.1 hcol with h | h
  · exact hd col h c' d hc
  · rw [List.mem_singleton] at h
    subst h
    fin_cases c'
    · simp [boundary] at hc; omega
    · simp [boundary] at hc; omega
    · exact ht d hc

/-! ## "Exactly one" is the original question -/

theorem exactlyC_one {α : Type*} (P : α → Prop) : ExactlyC 1 P ↔ ∃! a, P a := by
  constructor
  · rintro ⟨A, hA, hiff⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    exact ⟨a, (hiff a).1 (Finset.mem_singleton_self a),
      fun b hb => Finset.mem_singleton.1 ((hiff b).2 hb)⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨{a}, Finset.card_singleton a, fun b =>
      ⟨fun hb => (Finset.mem_singleton.1 hb) ▸ ha, fun hb => Finset.mem_singleton.2 (hu b hb)⟩⟩

theorem sC_one (cols : List Col) : ∀ (j : ℕ) (U : List Vec), SC n 1 cols j U ↔ S n cols j U
  | 0, _ => Iff.rfl
  | j + 1, U => by
    show ExactlyC 1 _ ↔ ∃! W, _
    rw [exactlyC_one]
    exact existsUnique_congr (fun W => and_congr Iff.rfl (sC_one cols j _))

theorem puzzleC_one (k : ℕ) (cols : List Col) (t : Cell) :
    PuzzleC n 1 k cols t ↔ Puzzle n k cols t := by
  unfold PuzzleC LevelC Puzzle Level
  exact exists_congr (fun V => and_congr Iff.rfl (sC_one _ _ V))

end Proofs

/-! ## Examples -/

theorem puzzleC_iff_of_check {n c : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {cols : List Col}
    {t : ℕ} (ht : t < n) (hd : digCheck n cols = true) :
    PuzzleC n c k cols (.dig t) ↔ decideLevelC n c k (cols ++ [boundary (.dig t)]) = true :=
  (puzzleC_iff hn k hk cols (.dig t) (digOK_of_check hd) (fun d hd => by cases hd; exact ht)).symm

/-- `11 + 1_ = 1__` in base 2 has exactly two solutions (`11 + 10 = 101`, `11 + 11 = 110`):
"yes" for "exactly two", "no" for "exactly one" (`section6_ex3`). -/
theorem exactly_two_ex3 : PuzzleC 2 2 2 ex3 (.dig 1) ∧ ¬ PuzzleC 2 1 2 ex3 (.dig 1) := by
  rw [puzzleC_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel),
    puzzleC_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- `10_ + 10_ = 2_0` in base 10 has exactly ten solutions. -/
theorem exactly_ten_ex1 : PuzzleC 10 10 2 ex1 (.dig 0) ∧ ¬ PuzzleC 10 9 2 ex1 (.dig 0) := by
  rw [puzzleC_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel),
    puzzleC_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Bookworm
