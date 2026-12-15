import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Bookworm addition puzzles: the level-`k` machines (Theorem A0 of `bookworm_in_p.md`)

An instance is a written addition in base `n`: columns `1..m` (least significant first), each
with three cells `a_i, b_i, s_i`, and a top cell `t`. A cell is a written digit or a blank of
some level. The boundary column `(0, 0, t)` is added on top. A filling (digits below `n` for the
blanks) is valid if carries `c_0 = 0, ..., c_{m+1} = 0` exist with
`a_i + b_i + c_{i-1} = s_i + n * c_i` in every column. The level-`k` question is
`∃ v_k ∃! v_{k-1} ... ∃! v_1 : the filling is valid`, where `v_j` fills the level-`j` blanks.

This file proves Sections 4.1-4.4 of the note: the capped-counting machines with state sets
`Q_1 = {0,1,2}^2` and `Q_{j+1} = Q_j → {0,1,2}` compute the right thing (Lemmas 1, 2, 3), and
the algorithm of Section 4.4 (a set of reachable states, column by column) decides the level-`k`
question for every `k ≥ 1` (`decideLevel_iff`, `puzzle_iff`). The running time is not
formalized, only that the machines read the columns one at a time with finitely many states
(`card_Q_succ`). Section 5 (Theorem A, no enumeration of digits) is not formalized.

Encoding. A column is a function `Fin 3 → Cell` (cells `0, 1, 2` are `a, b, s`). A filling of
the level-`j` blanks is a list with one digit triple per column, `0` at the cells that are not
level-`j` blanks (`fills`); this is a bijective encoding, so `∃!` over it is "exactly one
filling". Index shift: `Q 0 = Fin 2` are the carries, and the note's `Q_j` is `Q j` for `j ≥ 1`.
-/

namespace Bookworm

open Finset

/-- A cell: a written digit or a blank of some level. -/
inductive Cell
  | dig (d : ℕ)
  | blank (j : ℕ)
  deriving DecidableEq

/-- A column; cells `0`, `1`, `2` are the two addends and the sum. -/
abbrev Col := Fin 3 → Cell

/-- Digits for the cells of one column (only the entries at blanks are read). -/
abbrev Vec := Fin 3 → ℕ

/-- The digit in cell `c` when the blanks carry the digits `x`. -/
def digit (col : Col) (x : Vec) (c : Fin 3) : ℕ :=
  match col c with
  | .dig d => d
  | .blank _ => x c

/-- The column, with digits `x` in its blanks, allows carry `c` in and carry `c'` out. -/
def allows (n : ℕ) (col : Col) (x : Vec) (c c' : ℕ) : Prop :=
  digit col x 0 + digit col x 1 + c = digit col x 2 + n * c'

instance (n : ℕ) (col : Col) (x : Vec) (c c' : ℕ) : Decidable (allows n col x c c') :=
  inferInstanceAs (Decidable (_ = _))

/-- Validity: starting with carry `c`, carries exist that every column allows and the last one
is `0`. (Lists of different lengths are never valid.) -/
def Valid (n : ℕ) : ℕ → List Col → List Vec → Prop
  | c, [], [] => c = 0
  | c, col :: cols, x :: X => ∃ c', allows n col x c c' ∧ Valid n c' cols X
  | _, _, _ => False

/-- The local fillings of a column at level `j`: a digit below `n` at every blank of level `j`,
`0` at the other cells. -/
def loc (n : ℕ) (col : Col) (j : ℕ) : Finset Vec :=
  Fintype.piFinset (fun c => if col c = .blank j then range n else {0})

/-- The fillings of the level-`j` blanks: one local filling per column. -/
def fills (n j : ℕ) : List Col → Finset (List Vec)
  | [] => {[]}
  | col :: cols => (loc n col j).biUnion (fun w => (fills n j cols).image (List.cons w))

/-- Write the level-`j` digits `w` over the digits `u`. -/
def upd (col : Col) (j : ℕ) (u w : Vec) : Vec := fun c => if col c = .blank j then w c else u c

/-- `upd`, column by column. -/
def mergeL (j : ℕ) : List Col → List Vec → List Vec → List Vec
  | col :: cols, u :: U, w :: W => upd col j u w :: mergeL j cols U W
  | _, _, _ => []

/-- `S n cols j U`: "`∃! v_j ... ∃! v_1`: the filling is valid", the blanks of the levels above
`j` being filled by `U` (the statement `S_j(U)` of the note). -/
def S (n : ℕ) (cols : List Col) : ℕ → List Vec → Prop
  | 0, X => Valid n 0 cols X
  | j + 1, U => ∃! W, W ∈ fills n (j + 1) cols ∧ S n cols j (mergeL (j + 1) cols U W)

/-- The level-`k` question for a list of columns (boundary column included):
`∃ v_k ∃! v_{k-1} ... ∃! v_1 : valid`. -/
def Level (n k : ℕ) (cols : List Col) : Prop := ∃ V ∈ fills n k cols, S n cols (k - 1) V

/-- The boundary column `(0, 0, t)`. -/
def boundary (t : Cell) : Col := ![.dig 0, .dig 0, t]

/-- The level-`k` question for an instance with columns `cols` (column 1 first) and top cell
`t`. -/
def Puzzle (n k : ℕ) (cols : List Col) (t : Cell) : Prop := Level n k (cols ++ [boundary t])

/-! ## The machines (Section 4.2) -/

/-- State sets: `Q 0 = {0, 1}` (carries), `Q (j+1) = Q j → {0, 1, 2}`. -/
def Q : ℕ → Type
  | 0 => Fin 2
  | j + 1 => Q j → Fin 3

/-- `Q j` is finite with decidable equality. -/
def Q.inst : (j : ℕ) → Fintype (Q j) × DecidableEq (Q j)
  | 0 => (inferInstanceAs (Fintype (Fin 2)), inferInstanceAs (DecidableEq (Fin 2)))
  | j + 1 =>
    letI : Fintype (Q j) := (Q.inst j).1
    letI : DecidableEq (Q j) := (Q.inst j).2
    (inferInstanceAs (Fintype (Q j → Fin 3)), inferInstanceAs (DecidableEq (Q j → Fin 3)))

instance Q.fintype (j : ℕ) : Fintype (Q j) := (Q.inst j).1
instance Q.decEq (j : ℕ) : DecidableEq (Q j) := (Q.inst j).2

/-- `cap x = min 2 x`. -/
def cap (x : ℕ) : Fin 3 := ⟨min 2 x, by omega⟩

/-- Initial states: carry `0`, then "one way to reach the previous initial state". -/
def init : (j : ℕ) → Q j
  | 0 => (0 : Fin 2)
  | j + 1 => fun q => if q = init j then 1 else 0

/-- Accepting states: carry `0`, then "exactly one way to reach an accepting state". -/
def acc : (j : ℕ) → Q j → Bool
  | 0, c => decide (c = init 0)
  | j + 1, g => decide (min 2 (∑ q ∈ univ.filter (fun q => acc j q = true), (g q).val) = 1)

/-- The step functions: `step n j g col u` is the new level-`j` state after column `col`, when
the blanks of level above `j` carry the digits `u`. -/
def step (n : ℕ) : (j : ℕ) → Q j → Col → Vec → Q j
  | 0, c, _, _ => c
  | 1, g, col, u => fun c1 => cap (∑ w ∈ loc n col 1, ∑ c : Q 0,
      if allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
      then (g c).val else 0)
  | j + 2, g, col, u => fun q1 => cap (∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
      if step n (j + 1) q0 col (upd col (j + 2) u w) = q1 then (g q0).val else 0)

/-- Runs: the state after reading the columns. -/
def run (n j : ℕ) : Q j → List Col → List Vec → Q j
  | g, col :: cols, x :: X => run n j (step n j g col x) cols X
  | g, _, _ => g

/-- Section 4.4: the states of the level-`j` machine reachable by some filling of the
level-`(j+1)` blanks. -/
def reach (n j : ℕ) : Finset (Q j) → List Col → Finset (Q j)
  | R, [] => R
  | R, col :: cols =>
    reach n j (R.biUnion (fun g => (loc n col (j + 1)).image (step n j g col))) cols

/-- The algorithm of Section 4.4. Level 1: is component `0` of the level-1 run nonzero?
Level `k ≥ 2`: does a reachable state of the level-`(k-1)` machine accept? -/
def decideLevel (n : ℕ) : ℕ → List Col → Bool
  | 0, _ => false
  | 1, cols => decide (run n 1 (init 1) cols (cols.map (fun _ => 0)) (init 0) ≠ 0)
  | j + 2, cols => decide (∃ g ∈ reach n (j + 1) {init (j + 1)} cols, acc (j + 1) g = true)

/-- One transition of the level-`j` machine, as a relation: for `j = 0` the carries allowed by
a column, for `j ≥ 1` the graph of `step`. -/
def T (n : ℕ) : (j : ℕ) → Q j → Col → Vec → Q j → Prop
  | 0, c, col, x, c' => allows n col x (Fin.val (n := 2) c) (Fin.val (n := 2) c')
  | j + 1, g, col, x, g' => step n (j + 1) g col x = g'

instance T.decidable (n : ℕ) : (j : ℕ) → (s : Q j) → (col : Col) → (x : Vec) → (s' : Q j) →
    Decidable (T n j s col x s')
  | 0, s, col, x, s' =>
    inferInstanceAs (Decidable (allows n col x (Fin.val (n := 2) s) (Fin.val (n := 2) s')))
  | j + 1, s, col, x, s' => inferInstanceAs (Decidable (step n (j + 1) s col x = s'))

/-- A chain of transitions from `s` to `s'` along the columns. -/
def Path (n j : ℕ) : Q j → List Col → List Vec → Q j → Prop
  | s, [], [], s' => s = s'
  | s, col :: cols, x :: X, s' => ∃ s1, T n j s col x s1 ∧ Path n j s1 cols X s'
  | _, _, _, _ => False

/-- Written digits are digits. -/
def DigOK (n : ℕ) (cols : List Col) : Prop := ∀ col ∈ cols, ∀ c d, col c = .dig d → d < n

/-- All entries are below `n`. -/
def Bnd (n : ℕ) (X : List Vec) : Prop := ∀ x ∈ X, ∀ c, x c < n

/-! ## Sizes of the state sets -/

theorem card_Q_zero : Fintype.card (Q 0) = 2 := rfl

/-- `|Q_{j+1}| = 3 ^ |Q_j|`. -/
theorem card_Q_succ (j : ℕ) : Fintype.card (Q (j + 1)) = 3 ^ Fintype.card (Q j) := by
  have : Fintype.card (Q (j + 1)) = Fintype.card (Q j → Fin 3) := rfl
  rw [this, Fintype.card_fun, Fintype.card_fin]

/-- `|Q_1| = 9`. -/
theorem card_Q_one : Fintype.card (Q 1) = 9 := by rw [card_Q_succ, card_Q_zero]; rfl

section Proofs

open Classical

variable {n : ℕ}

/-! ## Basic facts -/

theorem mem_loc {col : Col} {j : ℕ} {w : Vec} :
    w ∈ loc n col j ↔ ∀ c, (col c = .blank j → w c < n) ∧ (col c ≠ .blank j → w c = 0) := by
  simp only [loc, Fintype.mem_piFinset]
  refine forall_congr' (fun c => ?_)
  by_cases h : col c = .blank j <;> simp [h]

theorem mem_fills_nil {j : ℕ} {W : List Vec} : W ∈ fills n j [] ↔ W = [] := by
  simp [fills]

theorem mem_fills_cons {j : ℕ} {col : Col} {cols : List Col} {W : List Vec} :
    W ∈ fills n j (col :: cols) ↔ ∃ w ∈ loc n col j, ∃ W' ∈ fills n j cols, W = w :: W' := by
  simp only [fills, mem_biUnion, mem_image]
  constructor
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩
  · rintro ⟨w, hw, W', hW', rfl⟩; exact ⟨w, hw, W', hW', rfl⟩

theorem length_of_mem_fills {j : ℕ} :
    ∀ {cols : List Col} {W : List Vec}, W ∈ fills n j cols → W.length = cols.length
  | [], W, h => by rw [mem_fills_nil.1 h]; rfl
  | _ :: _, _, h => by
    obtain ⟨w, -, W', hW', rfl⟩ := mem_fills_cons.1 h
    simp [length_of_mem_fills hW']

theorem bnd_of_mem_fills (hn : 0 < n) {j : ℕ} :
    ∀ {cols : List Col} {W : List Vec}, W ∈ fills n j cols → Bnd n W
  | [], W, h => by rw [mem_fills_nil.1 h]; intro x hx; simp at hx
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := mem_fills_cons.1 h
    intro x hx c
    rcases List.mem_cons.1 hx with rfl | hx
    · by_cases h' : col c = .blank j
      · exact ((mem_loc.1 hw) c).1 h'
      · rw [((mem_loc.1 hw) c).2 h']; exact hn
    · exact bnd_of_mem_fills hn hW' x hx c

theorem mergeL_cons (j : ℕ) (col : Col) (cols : List Col) (u : Vec) (U : List Vec) (w : Vec)
    (W : List Vec) : mergeL j (col :: cols) (u :: U) (w :: W) = upd col j u w :: mergeL j cols U W :=
  rfl

theorem length_mergeL (j : ℕ) : ∀ (cols : List Col) (U W : List Vec),
    U.length = cols.length → W.length = cols.length → (mergeL j cols U W).length = cols.length
  | [], _, _, _, _ => by simp [mergeL]
  | _ :: cols, _ :: U, _ :: W, hU, hW => by
    simp only [mergeL_cons, List.length_cons]
    rw [length_mergeL j cols U W (by simpa using hU) (by simpa using hW)]
  | _ :: _, [], _, hU, _ => by simp at hU
  | _ :: _, _ :: _, [], _, hW => by simp at hW

theorem bnd_mergeL (j : ℕ) : ∀ (cols : List Col) (U W : List Vec),
    Bnd n U → Bnd n W → Bnd n (mergeL j cols U W)
  | col :: cols, u :: U, w :: W, hU, hW => by
    intro x hx c
    rw [mergeL_cons] at hx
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

theorem mergeL_zero_of_mem_fills {j : ℕ} : ∀ {cols : List Col} {W : List Vec},
    W ∈ fills n j cols → mergeL j cols (cols.map (fun _ => 0)) W = W
  | [], W, h => by rw [mem_fills_nil.1 h]; rfl
  | col :: _, _, h => by
    obtain ⟨w, hw, W', hW', rfl⟩ := mem_fills_cons.1 h
    simp only [List.map_cons, mergeL_cons, mergeL_zero_of_mem_fills hW']
    congr 1
    funext c
    simp only [upd]
    split_ifs with hc
    · rfl
    · exact (((mem_loc.1 hw) c).2 hc).symm

/-! ## Capped counting (Section 4.1) -/

/-- The cap of a sum of products does not change when the first factors are capped. -/
theorem cap_sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    min 2 (∑ i ∈ s, min 2 (a i) * b i) = min 2 (∑ i ∈ s, a i * b i) := by
  by_cases h : ∃ i ∈ s, 2 ≤ a i ∧ 1 ≤ b i
  · obtain ⟨i, hi, ha, hb⟩ := h
    have e : min 2 (a i) = 2 := by omega
    have h1 : 2 ≤ ∑ i ∈ s, min 2 (a i) * b i :=
      le_trans (by rw [e]; omega)
        (Finset.single_le_sum (f := fun i => min 2 (a i) * b i) (fun _ _ => Nat.zero_le _) hi)
    have h2 : 2 ≤ ∑ i ∈ s, a i * b i :=
      le_trans (by have := Nat.mul_le_mul ha hb; omega)
        (Finset.single_le_sum (f := fun i => a i * b i) (fun _ _ => Nat.zero_le _) hi)
    omega
  · push Not at h
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    by_cases ha : a i < 2
    · rw [min_eq_right (by omega)]
    · have hb : b i = 0 := by have := h i hi (by omega); omega
      simp [hb]

theorem cap_sum' {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    min 2 (∑ i ∈ s, min 2 (a i)) = min 2 (∑ i ∈ s, a i) := by
  have := cap_sum s a (fun _ => 1)
  simpa using this

/-- "Exactly one" as a count. -/
theorem card_filter_eq_one {α : Type*} (F : Finset α) (P : α → Prop) [DecidablePred P] :
    (F.filter P).card = 1 ↔ ∃! W, W ∈ F ∧ P W := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ F.filter P := by rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, Finset.mem_filter.1 hmem, fun y hy => ?_⟩
    have : y ∈ F.filter P := Finset.mem_filter.2 hy
    rw [ha] at this
    exact Finset.mem_singleton.1 this
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, Finset.ext (fun y => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun h => h ▸ ha⟩

/-- Counting by fibers. -/
theorem sum_card_fiber {α β : Type*} [DecidableEq β] (F : Finset α) (f : α → β) (A : Finset β) :
    ∑ b ∈ A, (F.filter (fun a => f a = b)).card = (F.filter (fun a => f a ∈ A)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := A)
    (by intro a ha; exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro a _
  constructor
  · intro h; exact ⟨h ▸ hb, h⟩
  · intro h; exact h.2

theorem sum_swap3 {α β γ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (F : α → β → γ → ℕ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, F a b c = ∑ c ∈ r, ∑ b ∈ t, ∑ a ∈ s, F a b c :=
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, F a b c = ∑ b ∈ t, ∑ a ∈ s, ∑ c ∈ r, F a b c :=
        Finset.sum_comm
    _ = ∑ b ∈ t, ∑ c ∈ r, ∑ a ∈ s, F a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c ∈ r, ∑ b ∈ t, ∑ a ∈ s, F a b c := Finset.sum_comm

/-- Splitting the fillings of `col :: cols` by their first local filling. -/
theorem card_filter_fills_cons {j : ℕ} {col : Col} {cols : List Col} (P : List Vec → Prop)
    [DecidablePred P] :
    ((fills n j (col :: cols)).filter P).card
      = ∑ w ∈ loc n col j, ((fills n j cols).filter (fun W => P (w :: W))).card := by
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

/-! ## The transitions are deterministic -/

theorem T_det (hn : 0 < n) : ∀ {j : ℕ} {s : Q j} {col : Col} {x : Vec} {s1 s2 : Q j},
    T n j s col x s1 → T n j s col x s2 → s1 = s2
  | 0, _, _, _, s1, s2, h1, h2 => by
    simp only [T, allows] at h1 h2
    have : n * Fin.val (n := 2) s1 = n * Fin.val (n := 2) s2 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn this)
  | _ + 1, _, _, _, _, _, h1, h2 => by simp only [T] at h1 h2; rw [← h1, ← h2]

theorem step_val (j : ℕ) (g : Q (j + 1)) (col : Col) (u : Vec) (q1 : Q j) :
    ((step n (j + 1) g col u) q1).val = min 2 (∑ w ∈ loc n col (j + 1), ∑ q0 : Q j,
      if T n j q0 col (upd col (j + 1) u w) q1 then (g q0).val else 0) := by
  cases j <;> rfl

/-! ## Lemmas 1 and 2: the machines count -/

/-- The number of fillings of the level-`(j+1)` blanks that lead the level-`j` transitions from
`q0` to `q`. -/
noncomputable def cnt (n j : ℕ) (q0 : Q j) (cols : List Col) (U : List Vec) (q : Q j) : ℕ :=
  ((fills n (j + 1) cols).filter (fun W => Path n j q0 cols (mergeL (j + 1) cols U W) q)).card

theorem cnt_nil (j : ℕ) (q0 q : Q j) : cnt n j q0 [] [] q = if q0 = q then 1 else 0 := by
  by_cases h : q0 = q <;> simp [cnt, fills, mergeL, Path, h]

theorem cnt_cons (hn : 0 < n) (j : ℕ) (q0 : Q j) (col : Col) (cols : List Col) (u : Vec)
    (U : List Vec) (q : Q j) :
    cnt n j q0 (col :: cols) (u :: U) q = ∑ w ∈ loc n col (j + 1), ∑ s1 : Q j,
      if T n j q0 col (upd col (j + 1) u w) s1 then cnt n j s1 cols U q else 0 := by
  unfold cnt
  rw [card_filter_fills_cons]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [mergeL_cons, Path]
  by_cases h : ∃ s1, T n j q0 col (upd col (j + 1) u w) s1
  · obtain ⟨s1, hs1⟩ := h
    rw [Finset.sum_eq_single s1]
    · rw [if_pos hs1]
      refine congrArg Finset.card (Finset.filter_congr (fun W _ => ⟨?_, ?_⟩))
      · rintro ⟨s2, hs2, hp⟩
        rwa [T_det hn hs1 hs2]
      · intro hp; exact ⟨s1, hs1, hp⟩
    · intro s2 _ hne
      rw [if_neg]
      intro hs2
      exact hne (T_det hn hs1 hs2).symm
    · intro h; exact absurd (Finset.mem_univ s1) h
  · push Not at h
    rw [Finset.sum_eq_zero (fun s1 _ => if_neg (h s1))]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro W _ ⟨s1, hs1, _⟩
    exact h s1 hs1

/-- The general counting lemma (Lemmas 1 and 2 of the note, from any start state): the
level-`(j+1)` machine started in `g` ends, at `q`, with the cap of the number of ways to reach
`q`, each start `q0` weighted by `g q0`. -/
theorem run_count (hn : 0 < n) (j : ℕ) : ∀ (cols : List Col) (U : List Vec) (g : Q (j + 1))
    (q : Q j), U.length = cols.length →
    ((run n (j + 1) g cols U) q).val = min 2 (∑ q0 : Q j, (g q0).val * cnt n j q0 cols U q)
  | [], [], g, q, _ => by
    show (g q).val = _
    rw [Finset.sum_eq_single q]
    · rw [cnt_nil, if_pos rfl, mul_one]; have := (g q).isLt; omega
    · intro b _ hb; rw [cnt_nil, if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q) h
  | col :: cols, u :: U, g, q, hl => by
    show ((run n (j + 1) (step n (j + 1) g col u) cols U) q).val = _
    rw [run_count hn j cols U _ q (by simpa using hl)]
    simp only [step_val]
    rw [cap_sum]
    congr 1
    simp only [cnt_cons hn, Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3]
    refine Finset.sum_congr rfl (fun q0 _ => Finset.sum_congr rfl
      (fun w _ => Finset.sum_congr rfl (fun q1 _ => ?_)))
    split_ifs <;> simp [mul_comm]
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

theorem init_succ_apply (j : ℕ) (q : Q j) : init (j + 1) q = if q = init j then 1 else 0 := rfl

/-- Started in its initial state, the machine counts the fillings from the previous initial
state. -/
theorem run_init (hn : 0 < n) (j : ℕ) (cols : List Col) (U : List Vec) (q : Q j)
    (hl : U.length = cols.length) :
    ((run n (j + 1) (init (j + 1)) cols U) q).val = min 2 (cnt n j (init j) cols U q) := by
  rw [run_count hn j cols U _ q hl, Finset.sum_eq_single (init j)]
  · rw [init_succ_apply, if_pos rfl]; simp
  · intro b _ hb; rw [init_succ_apply, if_neg hb]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Level-0 chains are carry sequences. -/
theorem digit_lt {col : Col} {x : Vec} (hcol : ∀ c d, col c = .dig d → d < n)
    (hx : ∀ c, x c < n) (c : Fin 3) : digit col x c < n := by
  unfold digit
  split
  · next d h => exact hcol c d h
  · exact hx c

theorem path0_iff (hn : 0 < n) : ∀ (cols : List Col) (X : List Vec) (c : Q 0), DigOK n cols →
    Bnd n X → (Path n 0 c cols X (init 0) ↔ Valid n (Fin.val (n := 2) c) cols X)
  | [], [], c, _, _ => by
    simp only [Path, Valid, init]
    constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext h
  | col :: cols, x :: X, c, hd, hb => by
    simp only [Path, Valid, T]
    have hd' : DigOK n cols := fun col' h => hd col' (List.mem_cons_of_mem _ h)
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

/-- For `j ≥ 1` chains are runs. -/
theorem path_succ_iff (j : ℕ) : ∀ (cols : List Col) (X : List Vec) (s s' : Q (j + 1)),
    X.length = cols.length → (Path n (j + 1) s cols X s' ↔ run n (j + 1) s cols X = s')
  | [], [], s, s', _ => by simp [Path, run]
  | col :: cols, x :: X, s, s', hl => by
    simp only [Path, run, T]
    rw [← path_succ_iff j cols X _ s' (by simpa using hl)]
    constructor
    · rintro ⟨s1, rfl, h⟩; exact h
    · intro h; exact ⟨_, rfl, h⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl

/-- **Lemma 1** of the note: component `c` of the level-1 run is the cap of the number of
fillings of the level-1 blanks whose carries go from `0` to `c`. -/
theorem lemma1 (hn : 0 < n) (cols : List Col) (U : List Vec) (hl : U.length = cols.length)
    (c : Q 0) :
    ((run n 1 (init 1) cols U) c).val
      = min 2 ((fills n 1 cols).filter (fun W => Path n 0 (init 0) cols (mergeL 1 cols U W) c)).card :=
  run_init hn 0 cols U c hl

/-- **Lemma 2** of the note: for `j ≥ 1`, the level-`(j+1)` run at `q` is the cap of the number
of fillings `W` of the level-`(j+1)` blanks with `run_j(U, W) = q`. -/
theorem lemma2 (hn : 0 < n) (j : ℕ) (cols : List Col) (U : List Vec)
    (hl : U.length = cols.length) (q : Q (j + 1)) :
    ((run n (j + 2) (init (j + 2)) cols U) q).val
      = min 2 ((fills n (j + 2) cols).filter
          (fun W => run n (j + 1) (init (j + 1)) cols (mergeL (j + 2) cols U W) = q)).card := by
  rw [run_init hn (j + 1) cols U q hl]
  unfold cnt
  congr 2
  apply Finset.filter_congr
  intro W hW
  exact path_succ_iff j cols _ _ _ (length_mergeL _ _ _ _ hl (length_of_mem_fills hW))

/-! ## Lemma 3: the machines decide `S_j` -/

theorem acc_succ_iff (j : ℕ) (g : Q (j + 1)) :
    acc (j + 1) g = true ↔ min 2 (∑ q ∈ univ.filter (fun q => acc j q = true), (g q).val) = 1 := by
  simp [acc]

/-- **Lemma 3** of the note: `run_j(U, m+1) ∈ Acc_j ↔ S_j(U)`, for every `j ≥ 1`. -/
theorem lemma3 (hn : 0 < n) {cols : List Col} (hd : DigOK n cols) :
    ∀ (j : ℕ) (U : List Vec), U.length = cols.length → Bnd n U →
      (acc (j + 1) (run n (j + 1) (init (j + 1)) cols U) = true ↔ S n cols (j + 1) U)
  | 0, U, hl, hb => by
    rw [acc_succ_iff]
    have hA : ∑ q ∈ univ.filter (fun q => acc 0 q = true), ((run n 1 (init 1) cols U) q).val
        = ((run n 1 (init 1) cols U) (init 0)).val := by
      apply Finset.sum_eq_single (init 0)
      · intro b hb hne
        simp [acc] at hb
        exact absurd hb hne
      · intro h; exfalso; apply h; simp [acc]
    rw [hA, run_init hn 0 cols U (init 0) hl]
    have hc : cnt n 0 (init 0) cols U (init 0)
        = ((fills n 1 cols).filter (fun W => Valid n 0 cols (mergeL 1 cols U W))).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      exact path0_iff hn cols _ (init 0) hd (bnd_mergeL 1 cols U W hb (bnd_of_mem_fills hn hW))
    rw [hc]
    show _ ↔ ∃! W, W ∈ fills n 1 cols ∧ Valid n 0 cols (mergeL 1 cols U W)
    rw [← card_filter_eq_one]
    omega
  | j + 1, U, hl, hb => by
    rw [acc_succ_iff]
    have h1 : ∀ q, ((run n (j + 1 + 1) (init (j + 1 + 1)) cols U) q).val
        = min 2 ((fills n (j + 1 + 1) cols).filter
            (fun W => run n (j + 1) (init (j + 1)) cols (mergeL (j + 1 + 1) cols U W) = q)).card :=
      fun q => lemma2 hn j cols U hl q
    simp only [h1]
    rw [cap_sum', sum_card_fiber]
    have h2 : (fills n (j + 1 + 1) cols).filter (fun W => run n (j + 1) (init (j + 1)) cols
          (mergeL (j + 1 + 1) cols U W) ∈ univ.filter (fun q => acc (j + 1) q = true))
        = (fills n (j + 1 + 1) cols).filter
            (fun W => S n cols (j + 1) (mergeL (j + 1 + 1) cols U W)) := by
      apply Finset.filter_congr
      intro W hW
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact lemma3 hn hd j _ (length_mergeL _ _ _ _ hl (length_of_mem_fills hW))
        (bnd_mergeL _ _ _ _ hb (bnd_of_mem_fills hn hW))
    rw [h2]
    show _ ↔ ∃! W, W ∈ fills n (j + 1 + 1) cols ∧ S n cols (j + 1) (mergeL (j + 1 + 1) cols U W)
    rw [← card_filter_eq_one]
    omega

/-! ## Section 4.4: the outermost quantifier -/

theorem mem_reach (j : ℕ) : ∀ (cols : List Col) (R : Finset (Q j)) (g : Q j),
    g ∈ reach n j R cols ↔ ∃ g0 ∈ R, ∃ V ∈ fills n (j + 1) cols, run n j g0 cols V = g
  | [], R, g => by simp [reach, fills, run]
  | col :: cols, R, g => by
    rw [reach, mem_reach j cols]
    constructor
    · rintro ⟨g1, hg1, V', hV', rfl⟩
      simp only [mem_biUnion, mem_image] at hg1
      obtain ⟨g0, hg0, u, hu, rfl⟩ := hg1
      exact ⟨g0, hg0, u :: V', mem_fills_cons.2 ⟨u, hu, V', hV', rfl⟩, rfl⟩
    · rintro ⟨g0, hg0, V, hV, rfl⟩
      obtain ⟨u, hu, V', hV', rfl⟩ := mem_fills_cons.1 hV
      exact ⟨step n j g0 col u, mem_biUnion.2 ⟨g0, hg0, mem_image.2 ⟨u, hu, rfl⟩⟩, V', hV', rfl⟩

/-- **Theorem A0, correctness**: for every `k ≥ 1` the algorithm of Section 4.4 answers the
level-`k` question. -/
theorem decideLevel_iff (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (hd : DigOK n cols) :
    decideLevel n k cols = true ↔ Level n k cols := by
  match k, hk with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    show decide _ = true ↔ ∃ V ∈ fills n 1 cols, Valid n 0 cols V
    rw [decide_eq_true_iff, ne_eq, Fin.ext_iff]
    have hl : (cols.map (fun _ => (0 : Vec))).length = cols.length := by simp
    rw [show ((0 : Fin 3) : ℕ) = 0 from rfl, run_init hn 0 cols _ (init 0) hl]
    have hc : cnt n 0 (init 0) cols (cols.map (fun _ => 0)) (init 0)
        = ((fills n 1 cols).filter (fun W => Valid n 0 cols W)).card := by
      unfold cnt
      congr 1
      apply Finset.filter_congr
      intro W hW
      rw [mergeL_zero_of_mem_fills hW]
      exact path0_iff hn cols W (init 0) hd (bnd_of_mem_fills hn hW)
    rw [hc]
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
    show decide _ = true ↔ ∃ V ∈ fills n (j + 2) cols, S n cols (j + 1) V
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨g, hg, hacc⟩
      obtain ⟨g0, hg0, V, hV, rfl⟩ := (mem_reach (j + 1) cols _ g).1 hg
      rw [Finset.mem_singleton] at hg0
      subst hg0
      exact ⟨V, hV, (lemma3 hn hd j V (length_of_mem_fills hV) (bnd_of_mem_fills hn hV)).1 hacc⟩
    · rintro ⟨V, hV, hS⟩
      exact ⟨_, (mem_reach (j + 1) cols _ _).2 ⟨init (j + 1), Finset.mem_singleton_self _, V, hV,
        rfl⟩, (lemma3 hn hd j V (length_of_mem_fills hV) (bnd_of_mem_fills hn hV)).2 hS⟩

/-- The uniqueness test of level 1: component `0` of the level-1 run is `1` iff the puzzle has
exactly one solution. -/
theorem unique_iff (hn : 0 < n) (cols : List Col) (hd : DigOK n cols) :
    (run n 1 (init 1) cols (cols.map (fun _ => 0)) (init 0)).val = 1
      ↔ ∃! W, W ∈ fills n 1 cols ∧ Valid n 0 cols W := by
  have hl : (cols.map (fun _ => (0 : Vec))).length = cols.length := by simp
  rw [run_init hn 0 cols _ (init 0) hl]
  have hc : cnt n 0 (init 0) cols (cols.map (fun _ => 0)) (init 0)
      = ((fills n 1 cols).filter (fun W => Valid n 0 cols W)).card := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro W hW
    rw [mergeL_zero_of_mem_fills hW]
    exact path0_iff hn cols W (init 0) hd (bnd_of_mem_fills hn hW)
  rw [hc, ← card_filter_eq_one (fills n 1 cols) (fun W => Valid n 0 cols W)]
  omega

/-- **Theorem A0, correctness, for instances**: columns `1..m` and top cell `t` in base
`n ≥ 2`, written digits below `n`. -/
theorem puzzle_iff (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (t : Cell)
    (hd : DigOK n cols) (ht : ∀ d, t = .dig d → d < n) :
    decideLevel n k (cols ++ [boundary t]) = true ↔ Puzzle n k cols t := by
  refine decideLevel_iff (by omega) k hk _ ?_
  intro col hcol c d hc
  rcases List.mem_append.1 hcol with h | h
  · exact hd col h c d hc
  · rw [List.mem_singleton] at h
    subst h
    fin_cases c
    · simp [boundary] at hc; omega
    · simp [boundary] at hc; omega
    · exact ht d hc

end Proofs

end Bookworm
