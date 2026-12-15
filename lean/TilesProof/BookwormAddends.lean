import TilesProof.Bookworm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Section 8 of `bookworm_in_p.md`: more addends

The note: "With N addends the carry lies in {0, ..., N-1}; Q_1 becomes {0,1,2}^N, n^3 becomes
n^(N+1), and enough boundary columns must be added to absorb the last carry."

The Section 4 proofs are redone once for any bottom machine (`Frame`): columns of any kind with
`r` cells and their local fillings (`Shape`), and a deterministic check of one column at a time
on a finite state set `σ` (`T0`), which starts and must end in `s0`. The states of the higher
machines are `QS σ j` (`QS σ 0 = σ`, `QS σ (j+1) = QS σ j → {0, 1, 2}`). The level-`k` question
(`Shape.Level`) takes its bottom predicate `V0` as a parameter, and Theorem A0 for frames
(`Frame.decideLevel_iff`) holds whenever `V0` agrees with the bottom machine on fillings with
digits below `n`.

For `a + 1` addends (`ColA a`: cells `0, ..., a` the addends, cell `a + 1` the sum) the
question's bottom predicate is validity with carries that are any natural numbers (`ValidA`),
and the bottom machine reads carries in `{0, ..., a}` (`frameA`): with digits below `n` no carry
leaves that set (`carry_lt`, `validA_iff_path`). `addends_iff` is Theorem A0 for `a + 1`
addends, for every level `k ≥ 1`; `levelA_two` checks that two addends give the original
question; the kernel runs the algorithm on three examples with three addends, where carries
reach 2.
-/

namespace Bookworm

open Finset

/-! ## States over any bottom state set -/

/-- `QS σ 0 = σ`, `QS σ (j+1) = QS σ j → {0, 1, 2}`. -/
def QS (σ : Type) : ℕ → Type
  | 0 => σ
  | j + 1 => QS σ j → Fin 3

def QS.inst (σ : Type) [Fintype σ] [DecidableEq σ] :
    (j : ℕ) → Fintype (QS σ j) × DecidableEq (QS σ j)
  | 0 => (inferInstanceAs (Fintype σ), inferInstanceAs (DecidableEq σ))
  | j + 1 =>
    letI : Fintype (QS σ j) := (QS.inst σ j).1
    letI : DecidableEq (QS σ j) := (QS.inst σ j).2
    (inferInstanceAs (Fintype (QS σ j → Fin 3)), inferInstanceAs (DecidableEq (QS σ j → Fin 3)))

instance QS.fintype (σ : Type) [Fintype σ] [DecidableEq σ] (j : ℕ) : Fintype (QS σ j) :=
  (QS.inst σ j).1
instance QS.decEq (σ : Type) [Fintype σ] [DecidableEq σ] (j : ℕ) : DecidableEq (QS σ j) :=
  (QS.inst σ j).2

section States

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Initial states: `s0`, then "one way to reach the previous initial state". -/
def initS (s0 : σ) : (j : ℕ) → QS σ j
  | 0 => s0
  | j + 1 => fun q => if q = initS s0 j then 1 else 0

/-- Accepting states: `s0`, then "exactly one way to reach an accepting state". -/
def accS (s0 : σ) : (j : ℕ) → QS σ j → Bool
  | 0, c => decide (c = initS s0 0)
  | j + 1, g => decide (min 2 (∑ q ∈ univ.filter (fun q => accS s0 j q = true), (g q).val) = 1)

theorem initS_succ_apply (s0 : σ) (j : ℕ) (q : QS σ j) :
    initS s0 (j + 1) q = if q = initS s0 j then 1 else 0 := rfl

theorem accS_succ_iff (s0 : σ) (j : ℕ) (g : QS σ (j + 1)) :
    accS s0 (j + 1) g = true ↔
      min 2 (∑ q ∈ univ.filter (fun q => accS s0 j q = true), (g q).val) = 1 := by
  simp [accS]

end States

/-- Write the level-`j` digits `w` over the digits `u` (columns of `r` cells). -/
def updR {r : ℕ} (col : Fin r → Cell) (j : ℕ) (u w : Fin r → ℕ) : Fin r → ℕ :=
  fun c => if col c = .blank j then w c else u c

/-- All entries are below `n`. -/
def BndR (n : ℕ) {r : ℕ} (X : List (Fin r → ℕ)) : Prop := ∀ x ∈ X, ∀ c, x c < n

/-! ## The question for columns of any kind -/

/-- Columns of any kind `κ` with `r` cells (`π`), and their local fillings at each level (`L`),
`0` at the cells that are not blanks of that level. -/
structure Shape (κ : Type*) (r : ℕ) where
  π : κ → Fin r → Cell
  L : κ → ℕ → Finset (Fin r → ℕ)
  zero : ∀ col j, ∀ w ∈ L col j, ∀ c, π col c ≠ .blank j → w c = 0

namespace Shape

variable {κ : Type*} {r : ℕ} (F : Shape κ r)

def fills (j : ℕ) : List κ → Finset (List (Fin r → ℕ))
  | [] => {[]}
  | col :: cols => (F.L col j).biUnion (fun w => (fills j cols).image (List.cons w))

def mergeL (j : ℕ) : List κ → List (Fin r → ℕ) → List (Fin r → ℕ) → List (Fin r → ℕ)
  | col :: cols, u :: U, w :: W => updR (F.π col) j u w :: mergeL j cols U W
  | _, _, _ => []

/-- `S_j(U)` with the bottom predicate `V0` ("the filling is valid"). -/
def S (V0 : List κ → List (Fin r → ℕ) → Prop) (cols : List κ) : ℕ → List (Fin r → ℕ) → Prop
  | 0, X => V0 cols X
  | j + 1, U => ∃! W, W ∈ F.fills (j + 1) cols ∧ S V0 cols j (F.mergeL (j + 1) cols U W)

/-- The level-`k` question: `∃ v_k ∃! v_{k-1} ... ∃! v_1 : V0`. -/
def Level (V0 : List κ → List (Fin r → ℕ) → Prop) (k : ℕ) (cols : List κ) : Prop :=
  ∃ V ∈ F.fills k cols, F.S V0 cols (k - 1) V

theorem mem_fills_nil {j : ℕ} {W : List (Fin r → ℕ)} : W ∈ F.fills j [] ↔ W = [] := by
  simp [fills]

theorem mem_fills_cons {j : ℕ} {col : κ} {cols : List κ} {W : List (Fin r → ℕ)} :
    W ∈ F.fills j (col :: cols) ↔ ∃ w ∈ F.L col j, ∃ W' ∈ F.fills j cols, W = w :: W' := by
  simp only [fills, mem_biUnion, mem_image]
  constructor
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩

theorem length_of_mem_fills {j : ℕ} :
    ∀ {cols : List κ} {W : List (Fin r → ℕ)}, W ∈ F.fills j cols → W.length = cols.length
  | [], W, h => by rw [F.mem_fills_nil.1 h]; rfl
  | _ :: _, _, h => by
    obtain ⟨w, -, W', hW', rfl⟩ := F.mem_fills_cons.1 h
    simp [length_of_mem_fills hW']

theorem bnd_of_mem_fills {n : ℕ} (hL : ∀ col j, ∀ w ∈ F.L col j, ∀ c, w c < n) {j : ℕ} :
    ∀ {cols : List κ} {W : List (Fin r → ℕ)}, W ∈ F.fills j cols → BndR n W
  | [], W, h => by rw [F.mem_fills_nil.1 h]; intro x hx; simp at hx
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := F.mem_fills_cons.1 h
    intro x hx c
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hL col j _ hw c
    · exact bnd_of_mem_fills hL hW' x hx c

theorem mergeL_cons (j : ℕ) (col : κ) (cols : List κ) (u : Fin r → ℕ) (U : List (Fin r → ℕ))
    (w : Fin r → ℕ) (W : List (Fin r → ℕ)) :
    F.mergeL j (col :: cols) (u :: U) (w :: W) = updR (F.π col) j u w :: F.mergeL j cols U W :=
  rfl

theorem length_mergeL (j : ℕ) : ∀ (cols : List κ) (U W : List (Fin r → ℕ)),
    U.length = cols.length → W.length = cols.length → (F.mergeL j cols U W).length = cols.length
  | [], _, _, _, _ => by simp [mergeL]
  | _ :: cols, _ :: U, _ :: W, hU, hW => by
    simp only [F.mergeL_cons, List.length_cons]
    rw [length_mergeL j cols U W (by simpa using hU) (by simpa using hW)]
  | _ :: _, [], _, hU, _ => by simp at hU
  | _ :: _, _ :: _, [], _, hW => by simp at hW

theorem bnd_mergeL {n : ℕ} (j : ℕ) : ∀ (cols : List κ) (U W : List (Fin r → ℕ)),
    BndR n U → BndR n W → BndR n (F.mergeL j cols U W)
  | col :: cols, u :: U, w :: W, hU, hW => by
    intro x hx c
    rw [F.mergeL_cons] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [updR]
      split_ifs
      · exact hW w (by simp) c
      · exact hU u (by simp) c
    · exact bnd_mergeL j cols U W (fun y hy => hU y (by simp [hy]))
        (fun y hy => hW y (by simp [hy])) x hx c
  | [], _, _, _, _ => by intro x hx; simp [mergeL] at hx
  | _ :: _, [], _, _, _ => by intro x hx; simp [mergeL] at hx
  | _ :: _, _ :: _, [], _, _ => by intro x hx; simp [mergeL] at hx

theorem mergeL_zero_of_mem_fills {j : ℕ} : ∀ {cols : List κ} {W : List (Fin r → ℕ)},
    W ∈ F.fills j cols → F.mergeL j cols (cols.map (fun _ => 0)) W = W
  | [], W, h => by rw [F.mem_fills_nil.1 h]; rfl
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := F.mem_fills_cons.1 h
    simp only [List.map_cons, F.mergeL_cons, mergeL_zero_of_mem_fills hW']
    congr 1
    funext c
    simp only [updR]
    split_ifs with hc
    · rfl
    · exact (F.zero col j w hw c hc).symm

theorem card_filter_fills_cons {j : ℕ} {col : κ} {cols : List κ} (P : List (Fin r → ℕ) → Prop)
    [DecidablePred P] :
    ((F.fills j (col :: cols)).filter P).card
      = ∑ w ∈ F.L col j, ((F.fills j cols).filter (fun W => P (w :: W))).card := by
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

end Shape

/-! ## Bottom machines -/

/-- A shape with a deterministic check of one column at a time, on the states `σ`, starting in
`s0`; a filling passes if the check can go from `s0` back to `s0` along the columns. -/
structure Frame (κ : Type*) (r : ℕ) (σ : Type) extends Shape κ r where
  T0 : σ → κ → (Fin r → ℕ) → σ → Prop
  dec : ∀ s col x s', Decidable (T0 s col x s')
  det : ∀ s col x s1 s2, T0 s col x s1 → T0 s col x s2 → s1 = s2
  s0 : σ

namespace Frame

variable {κ : Type*} {r : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (F : Frame κ r σ)

instance decT0 (s : σ) (col : κ) (x : Fin r → ℕ) (s' : σ) : Decidable (F.T0 s col x s') :=
  F.dec s col x s'

def step : (j : ℕ) → QS σ j → κ → (Fin r → ℕ) → QS σ j
  | 0, c, _, _ => c
  | 1, g, col, u => fun (c1 : σ) => cap (∑ w ∈ F.L col 1, ∑ c : σ,
      if F.T0 c col (updR (F.π col) 1 u w) c1 then (g c).val else 0)
  | j + 2, g, col, u => fun q1 => cap (∑ w ∈ F.L col (j + 2), ∑ q0 : QS σ (j + 1),
      if step (j + 1) q0 col (updR (F.π col) (j + 2) u w) = q1 then (g q0).val else 0)

def run (j : ℕ) : QS σ j → List κ → List (Fin r → ℕ) → QS σ j
  | g, col :: cols, x :: X => run j (F.step j g col x) cols X
  | g, _, _ => g

def reach (j : ℕ) : Finset (QS σ j) → List κ → Finset (QS σ j)
  | R, [] => R
  | R, col :: cols =>
    reach j (R.biUnion (fun g => (F.L col (j + 1)).image (F.step j g col))) cols

/-- The algorithm of Section 4.4 over the frame. -/
def decideLevel : ℕ → List κ → Bool
  | 0, _ => false
  | 1, cols => decide (F.run 1 (initS F.s0 1) cols (cols.map (fun _ => 0)) F.s0 ≠ 0)
  | j + 2, cols =>
    decide (∃ g ∈ F.reach (j + 1) {initS F.s0 (j + 1)} cols, accS F.s0 (j + 1) g = true)

def T : (j : ℕ) → QS σ j → κ → (Fin r → ℕ) → QS σ j → Prop
  | 0, c, col, x, c' => F.T0 c col x c'
  | j + 1, g, col, x, g' => F.step (j + 1) g col x = g'

instance T.decidable : (j : ℕ) → (s : QS σ j) → (col : κ) → (x : Fin r → ℕ) → (s' : QS σ j) →
    Decidable (F.T j s col x s')
  | 0, s, col, x, s' => F.dec s col x s'
  | j + 1, s, col, x, s' => inferInstanceAs (Decidable (F.step (j + 1) s col x = s'))

def Path (j : ℕ) : QS σ j → List κ → List (Fin r → ℕ) → QS σ j → Prop
  | s, [], [], s' => s = s'
  | s, col :: cols, x :: X, s' => ∃ s1, F.T j s col x s1 ∧ Path j s1 cols X s'
  | _, _, _, _ => False

section Proofs

open Classical

theorem T_det : ∀ {j : ℕ} {s : QS σ j} {col : κ} {x : Fin r → ℕ} {s1 s2 : QS σ j},
    F.T j s col x s1 → F.T j s col x s2 → s1 = s2
  | 0, _, _, _, _, _, h1, h2 => F.det _ _ _ _ _ h1 h2
  | _ + 1, _, _, _, _, _, h1, h2 => by simp only [T] at h1 h2; rw [← h1, ← h2]

theorem step_val (j : ℕ) (g : QS σ (j + 1)) (col : κ) (u : Fin r → ℕ) (q1 : QS σ j) :
    ((F.step (j + 1) g col u) q1).val = min 2 (∑ w ∈ F.L col (j + 1), ∑ q0 : QS σ j,
      if F.T j q0 col (updR (F.π col) (j + 1) u w) q1 then (g q0).val else 0) := by
  cases j <;> rfl

noncomputable def cnt (j : ℕ) (q0 : QS σ j) (cols : List κ) (U : List (Fin r → ℕ))
    (q : QS σ j) : ℕ :=
  ((F.fills (j + 1) cols).filter (fun W => F.Path j q0 cols (F.mergeL (j + 1) cols U W) q)).card

theorem cnt_nil (j : ℕ) (q0 q : QS σ j) : F.cnt j q0 [] [] q = if q0 = q then 1 else 0 := by
  by_cases h : q0 = q <;> simp [cnt, Shape.fills, Shape.mergeL, Path, h]

theorem cnt_cons (j : ℕ) (q0 : QS σ j) (col : κ) (cols : List κ) (u : Fin r → ℕ)
    (U : List (Fin r → ℕ)) (q : QS σ j) :
    F.cnt j q0 (col :: cols) (u :: U) q = ∑ w ∈ F.L col (j + 1), ∑ s1 : QS σ j,
      if F.T j q0 col (updR (F.π col) (j + 1) u w) s1 then F.cnt j s1 cols U q else 0 := by
  unfold cnt
  rw [F.card_filter_fills_cons]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [F.mergeL_cons, Path]
  by_cases h : ∃ s1, F.T j q0 col (updR (F.π col) (j + 1) u w) s1
  · obtain ⟨s1, hs1⟩ := h
    rw [Finset.sum_eq_single s1]
    · rw [if_pos hs1]
      refine congrArg Finset.card (Finset.filter_congr (fun W _ => ⟨?_, ?_⟩))
      · rintro ⟨s2, hs2, hp⟩
        rwa [F.T_det hs1 hs2]
      · intro hp; exact ⟨s1, hs1, hp⟩
    · intro s2 _ hne
      rw [if_neg]
      intro hs2
      exact hne (F.T_det hs1 hs2).symm
    · intro h; exact absurd (Finset.mem_univ s1) h
  · push Not at h
    rw [Finset.sum_eq_zero (fun s1 _ => if_neg (h s1))]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro W _ ⟨s1, hs1, _⟩
    exact h s1 hs1

/-- Lemmas 1 and 2 of the note, from any start state. -/
theorem run_count (j : ℕ) : ∀ (cols : List κ) (U : List (Fin r → ℕ)) (g : QS σ (j + 1))
    (q : QS σ j), U.length = cols.length →
    ((F.run (j + 1) g cols U) q).val = min 2 (∑ q0 : QS σ j, (g q0).val * F.cnt j q0 cols U q)
  | [], [], g, q, _ => by
    show (g q).val = _
    rw [Finset.sum_eq_single q]
    · rw [F.cnt_nil, if_pos rfl, mul_one]; have := (g q).isLt; omega
    · intro b _ hb; rw [F.cnt_nil, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  | col :: cols, u :: U, g, q, hl => by
    show ((F.run (j + 1) (F.step (j + 1) g col u) cols U) q).val = _
    rw [run_count j cols U _ q (by simpa using hl)]
    simp only [F.step_val]
    rw [cap_sum]
    congr 1
    simp only [F.cnt_cons, Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3]
    refine Finset.sum_congr rfl (fun q0 _ => Finset.sum_congr rfl
      (fun w _ => Finset.sum_congr rfl (fun q1 _ => ?_)))
    split_ifs <;> simp [mul_comm]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem run_init (j : ℕ) (cols : List κ) (U : List (Fin r → ℕ)) (q : QS σ j)
    (hl : U.length = cols.length) :
    ((F.run (j + 1) (initS F.s0 (j + 1)) cols U) q).val
      = min 2 (F.cnt j (initS F.s0 j) cols U q) := by
  rw [F.run_count j cols U _ q hl, Finset.sum_eq_single (initS F.s0 j)]
  · rw [initS_succ_apply, if_pos rfl]; simp
  · intro b _ hb; rw [initS_succ_apply, if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem path_succ_iff (j : ℕ) : ∀ (cols : List κ) (X : List (Fin r → ℕ)) (s s' : QS σ (j + 1)),
    X.length = cols.length → (F.Path (j + 1) s cols X s' ↔ F.run (j + 1) s cols X = s')
  | [], [], s, s', _ => by simp [Path, run]
  | col :: cols, x :: X, s, s', hl => by
    simp only [Path, run, T]
    rw [← path_succ_iff j cols X _ s' (by simpa using hl)]
    constructor
    · rintro ⟨s1, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem lemma2 (j : ℕ) (cols : List κ) (U : List (Fin r → ℕ))
    (hl : U.length = cols.length) (q : QS σ (j + 1)) :
    ((F.run (j + 2) (initS F.s0 (j + 2)) cols U) q).val
      = min 2 ((F.fills (j + 2) cols).filter (fun W =>
          F.run (j + 1) (initS F.s0 (j + 1)) cols (F.mergeL (j + 2) cols U W) = q)).card := by
  rw [F.run_init (j + 1) cols U q hl]
  unfold cnt
  congr 2
  apply Finset.filter_congr
  intro W hW
  exact F.path_succ_iff j cols _ _ _ (F.length_mergeL _ _ _ _ hl (F.length_of_mem_fills hW))

/-- Lemma 3 of the note, for a frame whose bottom predicate `V0` agrees with the bottom machine
on fillings with digits below `n`. -/
theorem lemma3 {n : ℕ} (V0 : List κ → List (Fin r → ℕ) → Prop)
    (hL : ∀ col j, ∀ w ∈ F.L col j, ∀ c, w c < n) {cols : List κ}
    (hbr : ∀ X, BndR n X → X.length = cols.length → (V0 cols X ↔ F.Path 0 F.s0 cols X F.s0)) :
    ∀ (j : ℕ) (U : List (Fin r → ℕ)), U.length = cols.length → BndR n U →
      (accS F.s0 (j + 1) (F.run (j + 1) (initS F.s0 (j + 1)) cols U) = true ↔
        F.S V0 cols (j + 1) U)
  | 0, U, hl, hb => by
    rw [accS_succ_iff]
    have hA : ∑ q ∈ univ.filter (fun q => accS F.s0 0 q = true),
        ((F.run 1 (initS F.s0 1) cols U) q).val
          = ((F.run 1 (initS F.s0 1) cols U) (initS F.s0 0)).val := by
      apply Finset.sum_eq_single (initS F.s0 0)
      · intro b hb hne
        simp [accS] at hb
        exact absurd hb hne
      · intro h; exfalso; apply h; simp [accS]
    rw [hA, F.run_init 0 cols U (initS F.s0 0) hl]
    have hc : F.cnt 0 (initS F.s0 0) cols U (initS F.s0 0)
        = ((F.fills 1 cols).filter (fun W => V0 cols (F.mergeL 1 cols U W))).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      exact (hbr _ (F.bnd_mergeL 1 cols U W hb (F.bnd_of_mem_fills hL hW))
        (F.length_mergeL 1 cols U W hl (F.length_of_mem_fills hW))).symm
    rw [hc]
    show _ ↔ ∃! W, W ∈ F.fills 1 cols ∧ V0 cols (F.mergeL 1 cols U W)
    rw [← card_filter_eq_one]
    omega
  | j + 1, U, hl, hb => by
    rw [accS_succ_iff]
    have h1 : ∀ q, ((F.run (j + 1 + 1) (initS F.s0 (j + 1 + 1)) cols U) q).val
        = min 2 ((F.fills (j + 1 + 1) cols).filter (fun W =>
            F.run (j + 1) (initS F.s0 (j + 1)) cols (F.mergeL (j + 1 + 1) cols U W) = q)).card :=
      fun q => F.lemma2 j cols U hl q
    simp only [h1]
    rw [cap_sum', sum_card_fiber]
    have h2 : (F.fills (j + 1 + 1) cols).filter (fun W => F.run (j + 1) (initS F.s0 (j + 1)) cols
          (F.mergeL (j + 1 + 1) cols U W) ∈ univ.filter (fun q => accS F.s0 (j + 1) q = true))
        = (F.fills (j + 1 + 1) cols).filter
            (fun W => F.S V0 cols (j + 1) (F.mergeL (j + 1 + 1) cols U W)) := by
      apply Finset.filter_congr
      intro W hW
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact lemma3 V0 hL hbr j _ (F.length_mergeL _ _ _ _ hl (F.length_of_mem_fills hW))
        (F.bnd_mergeL _ _ _ _ hb (F.bnd_of_mem_fills hL hW))
    rw [h2]
    show _ ↔ ∃! W, W ∈ F.fills (j + 1 + 1) cols ∧
      F.S V0 cols (j + 1) (F.mergeL (j + 1 + 1) cols U W)
    rw [← card_filter_eq_one]
    omega

theorem mem_reach (j : ℕ) : ∀ (cols : List κ) (R : Finset (QS σ j)) (g : QS σ j),
    g ∈ F.reach j R cols ↔ ∃ g0 ∈ R, ∃ V ∈ F.fills (j + 1) cols, F.run j g0 cols V = g
  | [], R, g => by simp [reach, Shape.fills, run]
  | col :: cols, R, g => by
    rw [reach, mem_reach j cols]
    constructor
    · rintro ⟨g1, hg1, V', hV', rfl⟩
      simp only [mem_biUnion, mem_image] at hg1
      obtain ⟨g0, hg0, u, hu, rfl⟩ := hg1
      exact ⟨g0, hg0, u :: V', F.mem_fills_cons.2 ⟨u, hu, V', hV', rfl⟩, rfl⟩
    · rintro ⟨g0, hg0, V, hV, rfl⟩
      obtain ⟨u, hu, V', hV', rfl⟩ := F.mem_fills_cons.1 hV
      exact ⟨F.step j g0 col u, mem_biUnion.2 ⟨g0, hg0, mem_image.2 ⟨u, hu, rfl⟩⟩, V', hV', rfl⟩

/-- **Theorem A0 for every frame**: if the bottom predicate agrees with the bottom machine on
fillings with digits below `n`, the algorithm answers the level-`k` question for every
`k ≥ 1`. -/
theorem decideLevel_iff {n : ℕ} (V0 : List κ → List (Fin r → ℕ) → Prop)
    (hL : ∀ col j, ∀ w ∈ F.L col j, ∀ c, w c < n) (k : ℕ) (hk : 1 ≤ k) (cols : List κ)
    (hbr : ∀ X, BndR n X → X.length = cols.length → (V0 cols X ↔ F.Path 0 F.s0 cols X F.s0)) :
    F.decideLevel k cols = true ↔ F.Level V0 k cols := by
  match k, hk with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    show decide _ = true ↔ ∃ V ∈ F.fills 1 cols, V0 cols V
    rw [decide_eq_true_iff, ne_eq, Fin.ext_iff]
    have hl : (cols.map (fun _ => (0 : Fin r → ℕ))).length = cols.length := by simp
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, F.run_init 0 cols _ F.s0 hl]
    have hc : F.cnt 0 (initS F.s0 0) cols (cols.map (fun _ => 0)) F.s0
        = ((F.fills 1 cols).filter (fun W => V0 cols W)).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      rw [F.mergeL_zero_of_mem_fills hW]
      exact (hbr W (F.bnd_of_mem_fills hL hW) (F.length_of_mem_fills hW)).symm
    rw [hc]
    constructor
    · intro h
      obtain ⟨V, hV⟩ := Finset.card_pos.1 (by omega :
        0 < ((F.fills 1 cols).filter (fun W => V0 cols W)).card)
      exact ⟨V, (Finset.mem_filter.1 hV).1, (Finset.mem_filter.1 hV).2⟩
    · rintro ⟨V, hV, hv⟩
      have : 0 < ((F.fills 1 cols).filter (fun W => V0 cols W)).card :=
        Finset.card_pos.2 ⟨V, Finset.mem_filter.2 ⟨hV, hv⟩⟩
      omega
  | j + 2, _ =>
    show decide _ = true ↔ ∃ V ∈ F.fills (j + 2) cols, F.S V0 cols (j + 1) V
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨g, hg, hacc⟩
      obtain ⟨g0, hg0, V, hV, rfl⟩ := (F.mem_reach (j + 1) cols _ g).1 hg
      rw [Finset.mem_singleton] at hg0
      subst hg0
      exact ⟨V, hV, (F.lemma3 V0 hL hbr j V (F.length_of_mem_fills hV)
        (F.bnd_of_mem_fills hL hV)).1 hacc⟩
    · rintro ⟨V, hV, hS⟩
      exact ⟨_, (F.mem_reach (j + 1) cols _ _).2 ⟨initS F.s0 (j + 1),
        Finset.mem_singleton_self _, V, hV, rfl⟩, (F.lemma3 V0 hL hbr j V
          (F.length_of_mem_fills hV) (F.bnd_of_mem_fills hL hV)).2 hS⟩

end Proofs

end Frame

/-! ## More addends -/

/-- Columns for `a + 1` addends: cells `0, ..., a` are the addends, cell `a + 1` the sum. -/
abbrev ColA (a : ℕ) := Fin (a + 2) → Cell

abbrev VecA (a : ℕ) := Fin (a + 2) → ℕ

/-- The digit in cell `c` when the blanks carry the digits `x`. -/
def digitA {a : ℕ} (col : ColA a) (x : VecA a) (c : Fin (a + 2)) : ℕ :=
  match col c with
  | .dig d => d
  | .blank _ => x c

/-- The column allows carry `c` in and `c'` out: the addends and the carry in make the sum digit
plus `n` times the carry out. -/
def allowsA (n : ℕ) {a : ℕ} (col : ColA a) (x : VecA a) (c c' : ℕ) : Prop :=
  (∑ i : Fin (a + 1), digitA col x i.castSucc) + c = digitA col x (Fin.last (a + 1)) + n * c'

instance (n : ℕ) {a : ℕ} (col : ColA a) (x : VecA a) (c c' : ℕ) :
    Decidable (allowsA n col x c c') :=
  inferInstanceAs (Decidable (_ = _))

/-- Validity: starting with carry `c`, carries (any natural numbers) exist that every column
allows, and the last one is `0`. -/
def ValidA (n : ℕ) {a : ℕ} : ℕ → List (ColA a) → List (VecA a) → Prop
  | c, [], [] => c = 0
  | c, col :: cols, x :: X => ∃ c', allowsA n col x c c' ∧ ValidA n c' cols X
  | _, _, _ => False

/-- The local fillings: a digit below `n` at every blank of level `j`, `0` at the other cells. -/
def locA (n : ℕ) {a : ℕ} (col : ColA a) (j : ℕ) : Finset (VecA a) :=
  Fintype.piFinset (fun c => if col c = .blank j then range n else {0})

theorem mem_locA {n a : ℕ} {col : ColA a} {j : ℕ} {w : VecA a} :
    w ∈ locA n col j ↔ ∀ c, (col c = .blank j → w c < n) ∧ (col c ≠ .blank j → w c = 0) := by
  simp only [locA, Fintype.mem_piFinset]
  refine forall_congr' (fun c => ?_)
  by_cases h : col c = .blank j <;> simp [h]

def shapeA (n a : ℕ) : Shape (ColA a) (a + 2) where
  π := id
  L := locA n
  zero := fun _ _ _ hw c hc => ((mem_locA.1 hw) c).2 hc

/-- The level-`k` question for `a + 1` addends (boundary columns included in `cols`). -/
def LevelA (n a k : ℕ) (cols : List (ColA a)) : Prop := (shapeA n a).Level (ValidA n 0) k cols

/-- The bottom machine for `a + 1` addends reads carries `0, ..., a`. -/
def frameA (n a : ℕ) (hn : 0 < n) : Frame (ColA a) (a + 2) (Fin (a + 1)) where
  toShape := shapeA n a
  T0 := fun c col x c' => allowsA n col x c.val c'.val
  dec := fun c col x c' => inferInstanceAs (Decidable (allowsA n col x c.val c'.val))
  det := fun _ _ _ s1 s2 h1 h2 => by
    simp only [allowsA] at h1 h2
    have : n * s1.val = n * s2.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn this)
  s0 := 0

/-- Written digits are digits. -/
def DigOKA (n : ℕ) {a : ℕ} (cols : List (ColA a)) : Prop :=
  ∀ col ∈ cols, ∀ c d, col c = .dig d → d < n

theorem digitA_lt {n a : ℕ} {col : ColA a} {x : VecA a} (hcol : ∀ c d, col c = .dig d → d < n)
    (hx : ∀ c, x c < n) (c : Fin (a + 2)) : digitA col x c < n := by
  unfold digitA
  split
  · next d h => exact hcol c d h
  · exact hx c

/-- With digits below `n`, a carry of at most `a` is followed by a carry of at most `a`. -/
theorem carry_lt {n a : ℕ} {col : ColA a} {x : VecA a} (hcol : ∀ c d, col c = .dig d → d < n)
    (hx : ∀ c, x c < n) {c c' : ℕ} (hc : c < a + 1) (h : allowsA n col x c c') : c' < a + 1 := by
  have hs : ∑ i : Fin (a + 1), (digitA col x i.castSucc + 1) ≤ ∑ _i : Fin (a + 1), n :=
    Finset.sum_le_sum (fun i _ => digitA_lt hcol hx i.castSucc)
  have e1 : ∑ i : Fin (a + 1), (digitA col x i.castSucc + 1) =
      ∑ i : Fin (a + 1), digitA col x i.castSucc + (a + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ,
      Fintype.card_fin, Nat.mul_one]
  have e2 : ∑ _i : Fin (a + 1), n = n * (a + 1) := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [e1, e2] at hs
  unfold allowsA at h
  by_contra hcon
  have : n * (a + 1) ≤ n * c' := Nat.mul_le_mul_left n (by omega)
  omega

/-- Validity with carries is a path of the bottom machine (for digits below `n`). -/
theorem validA_iff_path {n a : ℕ} (hn : 0 < n) : ∀ (cols : List (ColA a)) (X : List (VecA a))
    (c : Fin (a + 1)), DigOKA n cols → BndR n X →
    (ValidA n c.val cols X ↔ (frameA n a hn).Path 0 c cols X (0 : Fin (a + 1)))
  | [], [], c, _, _ => by
    show c.val = 0 ↔ c = (0 : Fin (a + 1))
    rw [Fin.ext_iff, Fin.val_zero]
  | col :: cols, x :: X, c, hd, hb => by
    simp only [ValidA, Frame.Path, Frame.T]
    have hd' : DigOKA n cols := fun col' h => hd col' (List.mem_cons_of_mem _ h)
    have hb' : BndR n X := fun y h => hb y (List.mem_cons_of_mem _ h)
    constructor
    · rintro ⟨c', ha, hv⟩
      have hc' := carry_lt (hd col List.mem_cons_self) (hb x List.mem_cons_self) c.isLt ha
      exact ⟨⟨c', hc'⟩, ha, (validA_iff_path hn cols X ⟨c', hc'⟩ hd' hb').1 hv⟩
    · rintro ⟨s1, ha, hp⟩
      exact ⟨s1.val, ha, (validA_iff_path hn cols X s1 hd' hb').2 hp⟩
  | [], _ :: _, _, _, _ => by simp [ValidA, Frame.Path]
  | _ :: _, [], _, _, _ => by simp [ValidA, Frame.Path]

/-- **More addends** (Section 8 of the note): for `a + 1` addends, digits below `n`, and every
level `k ≥ 1`, the algorithm of Section 4 with carries `0, ..., a` answers the level-`k`
question. -/
theorem addends_iff {n a : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List (ColA a))
    (hd : DigOKA n cols) :
    (frameA n a hn).decideLevel k cols = true ↔ LevelA n a k cols :=
  (frameA n a hn).decideLevel_iff (ValidA n 0)
    (fun col j w hw c => by
      by_cases h : col c = .blank j
      · exact ((mem_locA.1 hw) c).1 h
      · rw [((mem_locA.1 hw) c).2 h]; exact hn)
    k hk cols
    (fun X hX _ => by
      have h := validA_iff_path hn cols X 0 hd hX
      rwa [Fin.val_zero] at h)

/-! ## Two addends: the original question -/

theorem allowsA_two {n : ℕ} (col : Col) (x : Vec) (c c' : ℕ) :
    allowsA n (a := 1) col x c c' ↔ allows n col x c c' := by
  unfold allowsA allows
  rw [Fin.sum_univ_two]
  rfl

theorem validA_two {n : ℕ} : ∀ (c : ℕ) (cols : List Col) (X : List Vec),
    ValidA n (a := 1) c cols X ↔ Valid n c cols X
  | c, [], [] => Iff.rfl
  | c, col :: cols, x :: X => by
    have ih : ∀ c', ValidA n (a := 1) c' cols X ↔ Valid n c' cols X :=
      fun c' => validA_two c' cols X
    simp only [ValidA, Valid, allowsA_two, ih]
  | _, [], _ :: _ => by simp [ValidA, Valid]
  | _, _ :: _, [] => by simp [ValidA, Valid]

theorem fillsA_two {n : ℕ} (j : ℕ) : ∀ cols : List Col, (shapeA n 1).fills j cols = fills n j cols
  | [] => rfl
  | col :: cols => by
    show (locA n col j).biUnion (fun w => ((shapeA n 1).fills j cols).image (List.cons w)) = _
    rw [fillsA_two j cols]
    rfl

theorem mergeLA_two {n : ℕ} (j : ℕ) : ∀ (cols : List Col) (U W : List Vec),
    (shapeA n 1).mergeL j cols U W = mergeL j cols U W
  | col :: cols, u :: U, w :: W => by
    show updR col j u w :: (shapeA n 1).mergeL j cols U W = upd col j u w :: mergeL j cols U W
    rw [mergeLA_two j cols U W]
    rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

theorem SA_two {n : ℕ} (cols : List Col) : ∀ (j : ℕ) (U : List Vec),
    (shapeA n 1).S (ValidA n 0) cols j U ↔ S n cols j U
  | 0, U => validA_two 0 cols U
  | j + 1, U => by
    show (∃! W, W ∈ (shapeA n 1).fills (j + 1) cols ∧
        (shapeA n 1).S (ValidA n 0) cols j ((shapeA n 1).mergeL (j + 1) cols U W)) ↔
      ∃! W, W ∈ fills n (j + 1) cols ∧ S n cols j (mergeL (j + 1) cols U W)
    simp only [fillsA_two, mergeLA_two, SA_two cols j]

/-- Two addends give the original question. -/
theorem levelA_two {n : ℕ} (k : ℕ) (cols : List Col) : LevelA n 1 k cols ↔ Level n k cols := by
  show (∃ V ∈ (shapeA n 1).fills k cols, (shapeA n 1).S (ValidA n 0) cols (k - 1) V) ↔
    ∃ V ∈ fills n k cols, S n cols (k - 1) V
  simp only [fillsA_two, SA_two]

/-! ## Examples with three addends -/

/-- A checkable form of `DigOKA`. -/
def digCheckA (n : ℕ) {a : ℕ} (cols : List (ColA a)) : Bool :=
  cols.all (fun col => (List.finRange (a + 2)).all (fun c => match col c with
    | .dig d => decide (d < n)
    | .blank _ => true))

theorem digOKA_of_check {n a : ℕ} {cols : List (ColA a)} (h : digCheckA n cols = true) :
    DigOKA n cols := by
  intro col hcol c d hc
  simp only [digCheckA, List.all_eq_true] at h
  have := h col hcol c (List.mem_finRange c)
  rw [hc] at this
  simpa using this

/-- `9 + 9 + 9 = __` in base 10 (the blanks of level 1, then a boundary column): solvable
(`27`), with a carry of 2. -/
theorem three_ex1 : LevelA 10 2 1 [![.dig 9, .dig 9, .dig 9, .blank 1],
    ![.dig 0, .dig 0, .dig 0, .blank 1], ![.dig 0, .dig 0, .dig 0, .dig 0]] :=
  (addends_iff (by omega) 1 le_rfl _ (digOKA_of_check (by decide +kernel))).1 (by decide +kernel)

/-- `X + _ + _ = 2_` in base 10 (`X` of level 2): level-2 answer "yes" (`X = 2` leaves only
`2 + 9 + 9 = 20`). -/
theorem three_ex2 : LevelA 10 2 2 [![.blank 2, .blank 1, .blank 1, .blank 1],
    ![.dig 0, .dig 0, .dig 0, .dig 2], ![.dig 0, .dig 0, .dig 0, .dig 0]] :=
  (addends_iff (by omega) 2 (by omega) _ (digOKA_of_check (by decide +kernel))).1
    (by decide +kernel)

/-- `X + _ + _ = 1_` in base 10 (`X` of level 2): level-2 answer "no" (every `X` leaves at
least two solutions). -/
theorem three_ex3 : ¬ LevelA 10 2 2 [![.blank 2, .blank 1, .blank 1, .blank 1],
    ![.dig 0, .dig 0, .dig 0, .dig 1], ![.dig 0, .dig 0, .dig 0, .dig 0]] := by
  rw [← addends_iff (by omega) 2 (by omega) _ (digOKA_of_check (by decide +kernel))]
  decide +kernel

end Bookworm
