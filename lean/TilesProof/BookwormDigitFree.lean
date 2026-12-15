import TilesProof.Bookworm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# Section 5 of `bookworm_in_p.md`: the digit-free view (Lemmas 4, 5 and 6)

* Lemma 4 (`lemma4`, `step_eq_B`): the step of the level-`j` machine at a column depends on the
  digits of the blanks above level `j` only through one integer, the signed sum `x(u)` of the
  cells not filled at levels `1..j` (`e = a + b - s`: addend cells with `+`, the sum cell with
  `-`). `B n col j x` is that map on states, for every integer `x` (the note's `T_j(β_j(x))`).
* Lemma 5 (`lemma5`, for finite end points `lo ≤ hi`): the capped number of local fillings `w`
  with `lo ≤ x + d(w) ≤ hi`, with the facts behind it about the signed sums `d(w)`; for infinite
  end points `lemma5_top` (`hi = +∞`), `lemma5_bot` (`lo = -∞`) and `lemma5_all` (both), each
  reduced to the finite case with an end point far enough out.
* Lemma 6 (`lemma6`): `x ↦ B n col j x` changes value at no more than 384 integers, so it is
  constant on at most 385 intervals (the note proves 469). The proof tracks change points: a
  level with blanks in the column multiplies them by at most 4 (`changes_next`), starting from
  the 6 change points of the carry test (`chi_changes`), and a column has blanks of at most 3
  levels.

Not formalized: the algorithm of Section 5.5 that computes the pieces without trying digits,
the bound on the size of the numbers, and the running time.
-/

namespace Bookworm

open Finset

/-- The sign of a cell in `e = a + b - s`. -/
def sgn : Fin 3 → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => -1

/-- Cell `c` is given at level `j`: written, or a blank of level `0` or above `j` (so it is not
filled at the levels `1..j`). -/
def given (col : Col) (j : ℕ) (c : Fin 3) : Bool :=
  match col c with
  | .dig _ => true
  | .blank l => l == 0 || decide (j < l)

/-- `x(u)`: the signed sum of the cells given at level `j`, with the digits `u` at the blanks. -/
def xsum (col : Col) (j : ℕ) (u : Vec) : ℤ :=
  ∑ c : Fin 3, if given col j c then sgn c * (digit col u c : ℤ) else 0

/-- `d(w)`: the signed sum of the level-`j` blanks, filled with `w`. -/
def dsum (col : Col) (j : ℕ) (w : Vec) : ℤ :=
  ∑ c : Fin 3, if col c = .blank j then sgn c * (w c : ℤ) else 0

theorem given_zero (col : Col) (c : Fin 3) : given col 0 c = true := by
  unfold given
  cases col c with
  | dig d => rfl
  | blank l => cases l <;> simp

theorem xsum_zero (col : Col) (x : Vec) :
    xsum col 0 x = (digit col x 0 : ℤ) + digit col x 1 - digit col x 2 := by
  simp only [xsum, given_zero, if_true, Fin.sum_univ_three, sgn]
  omega

/-- A column allows `(c, c')` iff `e = n c' - c` (Section 5.1). -/
theorem allows_iff_xsum {n : ℕ} {col : Col} {x : Vec} {c c1 : ℕ} :
    allows n col x c c1 ↔ xsum col 0 x = (n : ℤ) * c1 - c := by
  rw [xsum_zero]
  unfold allows
  constructor
  · intro h
    have : ((digit col x 0 + digit col x 1 + c : ℕ) : ℤ) = ((digit col x 2 + n * c1 : ℕ) : ℤ) :=
      congrArg _ h
    push_cast at this
    omega
  · intro h
    have : ((digit col x 0 + digit col x 1 + c : ℕ) : ℤ) = ((digit col x 2 + n * c1 : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast this

/-- Filling the level-`(j+1)` blanks moves their digits from `d(w)` into `x`. -/
theorem xsum_upd (col : Col) (j : ℕ) (u w : Vec) :
    xsum col j (upd col (j + 1) u w) = xsum col (j + 1) u + dsum col (j + 1) w := by
  unfold xsum dsum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  unfold given digit upd
  cases h : col c with
  | dig d => simp
  | blank l =>
    simp only [Cell.blank.injEq]
    by_cases hl : l = j + 1
    · subst hl; simp
    · have e : (l = 0 ∨ j < l) ↔ (l = 0 ∨ j + 1 < l) := by omega
      simp [hl, e]

/-- **Lemma 4** (Section 5.2), in the form the algorithm needs: the step of the level-`j` machine
(`j ≥ 1`) at a column depends on the digits `u` only through `x(u)`. -/
theorem lemma4 {n : ℕ} : ∀ (j : ℕ) (g : Q (j + 1)) (col : Col) (u u' : Vec),
    xsum col (j + 1) u = xsum col (j + 1) u' → step n (j + 1) g col u = step n (j + 1) g col u'
  | 0, g, col, u, u', h => by
    funext c1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => ?_))
    have e : allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1) ↔
        allows n col (upd col 1 u' w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1) := by
      rw [allows_iff_xsum, allows_iff_xsum, xsum_upd, xsum_upd, h]
    by_cases ha : allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
    · rw [if_pos ha, if_pos (e.1 ha)]
    · rw [if_neg ha, if_neg (fun h' => ha (e.2 h'))]
  | j + 1, g, col, u, u', h => by
    funext q1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun q0 _ => ?_))
    rw [lemma4 j q0 col (upd col (j + 2) u w) (upd col (j + 2) u' w)
      (by rw [xsum_upd, xsum_upd, h])]

/-! ## Lemma 5: counting the fillings whose signed sum lands in an interval -/

section Lemma5

variable {n : ℕ} {col : Col} {j : ℕ}

/-- `r+`: the number of level-`j` blanks among the addend cells. -/
def rp (col : Col) (j : ℕ) : ℕ :=
  (if col 0 = .blank j then 1 else 0) + (if col 1 = .blank j then 1 else 0)

/-- `r-`: `1` if the sum cell is a level-`j` blank. -/
def rm (col : Col) (j : ℕ) : ℕ := if col 2 = .blank j then 1 else 0

/-- `dmin = -(n-1) r-` and `dmax = (n-1) r+`, as in (2). -/
def dmin (n : ℕ) (col : Col) (j : ℕ) : ℤ := -(((n : ℤ) - 1) * (rm col j : ℤ))

def dmax (n : ℕ) (col : Col) (j : ℕ) : ℤ := ((n : ℤ) - 1) * (rp col j : ℤ)

/-- `hits(x)`: the number of local fillings `w` at level `j` with `lo ≤ x + d(w) ≤ hi`. -/
def hits (n : ℕ) (col : Col) (j : ℕ) (lo hi x : ℤ) : ℕ :=
  ((loc n col j).filter (fun w => lo ≤ x + dsum col j w ∧ x + dsum col j w ≤ hi)).card

/-- The local filling with digits `a0, a1, a2` at the level-`j` blanks. -/
def mk (col : Col) (j : ℕ) (a0 a1 a2 : ℕ) : Vec :=
  fun c => if col c = .blank j then ![a0, a1, a2] c else 0

theorem dsum_eq (w : Vec) : dsum col j w = (if col 0 = .blank j then (w 0 : ℤ) else 0)
    + (if col 1 = .blank j then (w 1 : ℤ) else 0) - (if col 2 = .blank j then (w 2 : ℤ) else 0) := by
  simp only [dsum, Fin.sum_univ_three, sgn]
  split_ifs <;> omega

theorem mk_mem {a0 a1 a2 : ℕ} (h0 : col 0 = .blank j → a0 < n) (h1 : col 1 = .blank j → a1 < n)
    (h2 : col 2 = .blank j → a2 < n) : mk col j a0 a1 a2 ∈ loc n col j := by
  rw [mem_loc]
  intro c
  fin_cases c <;> simp (config := {contextual := true}) [mk, h0, h1, h2]

theorem mk_apply0 {a0 a1 a2 : ℕ} (h : col 0 = .blank j) : mk col j a0 a1 a2 0 = a0 := by
  simp [mk, h]

theorem mk_apply1 {a0 a1 a2 : ℕ} (h : col 1 = .blank j) : mk col j a0 a1 a2 1 = a1 := by
  simp [mk, h]

theorem mk_apply2 {a0 a1 a2 : ℕ} (h : col 2 = .blank j) : mk col j a0 a1 a2 2 = a2 := by
  simp [mk, h]

theorem dsum_mk (a0 a1 a2 : ℕ) : dsum col j (mk col j a0 a1 a2)
    = (if col 0 = .blank j then (a0 : ℤ) else 0) + (if col 1 = .blank j then (a1 : ℤ) else 0)
      - (if col 2 = .blank j then (a2 : ℤ) else 0) := by
  rw [dsum_eq]
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [mk, h0, h1, h2]

/-- Every local filling lies between `dmin` and `dmax`. -/
theorem dsum_bounds {w : Vec} (hw : w ∈ loc n col j) :
    dmin n col j ≤ dsum col j w ∧ dsum col j w ≤ dmax n col j := by
  have a := mem_loc.1 hw
  have a0 := a 0
  have a1 := a 1
  have a2 := a 2
  rw [dsum_eq]
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [dmin, dmax, rp, rm, h0, h1, h2] at a0 a1 a2 ⊢ <;>
    omega

/-- Fact (i): every integer between `dmin` and `dmax` is the signed sum of a local filling. -/
theorem exists_dsum (hn : 1 ≤ n) {t : ℤ} (ht1 : dmin n col j ≤ t) (ht2 : t ≤ dmax n col j) :
    ∃ w ∈ loc n col j, dsum col j w = t := by
  rcases le_or_gt 0 t with ht | ht
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, by omega⟩
    refine ⟨mk col j (min k (n - 1)) (k - (if col 0 = .blank j then min k (n - 1) else 0)) 0,
      mk_mem (fun _ => by omega) (fun h1 => ?_) (fun _ => by omega), ?_⟩
    · by_cases h0 : col 0 = .blank j <;>
        simp [dmax, rp, h0, h1] at ht2 ⊢ <;> omega
    · rw [dsum_mk]
      by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
        by_cases h2 : col 2 = .blank j <;> simp [dmax, rp, h0, h1, h2] at ht2 ⊢ <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = -(k : ℤ) := ⟨t.natAbs, by omega⟩
    refine ⟨mk col j 0 0 k, mk_mem (fun _ => by omega) (fun _ => by omega) (fun h2 => ?_), ?_⟩
    · simp [dmin, rm, h2] at ht1; omega
    · rw [dsum_mk]
      by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
        by_cases h2 : col 2 = .blank j <;> simp [dmin, rm, h0, h1, h2] at ht1 ⊢ <;> omega

/-- Fact (ii), with the extreme fillings: the signed sum `dmax` is reached only by one filling. -/
theorem eq_of_dmax {w w' : Vec} (hw : w ∈ loc n col j) (hw' : w' ∈ loc n col j)
    (h : dsum col j w = dmax n col j) (h' : dsum col j w' = dmax n col j) : w = w' := by
  have a := mem_loc.1 hw
  have b := mem_loc.1 hw'
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  rw [dsum_eq] at h h'
  funext c
  fin_cases c <;>
  · by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
      by_cases h2 : col 2 = .blank j <;>
      simp [dmax, rp, h0, h1, h2] at a0 a1 a2 b0 b1 b2 h h' ⊢ <;> omega

theorem eq_of_dmin {w w' : Vec} (hw : w ∈ loc n col j) (hw' : w' ∈ loc n col j)
    (h : dsum col j w = dmin n col j) (h' : dsum col j w' = dmin n col j) : w = w' := by
  have a := mem_loc.1 hw
  have b := mem_loc.1 hw'
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  rw [dsum_eq] at h h'
  funext c
  fin_cases c <;>
  · by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
      by_cases h2 : col 2 = .blank j <;>
      simp [dmin, rm, h0, h1, h2] at a0 a1 a2 b0 b1 b2 h h' ⊢ <;> omega

/-- Fact (iv): with at most one level-`j` blank, the signed sum determines the filling. -/
theorem eq_of_dsum_eq (hr : rp col j + rm col j ≤ 1) {w w' : Vec} (hw : w ∈ loc n col j)
    (hw' : w' ∈ loc n col j) (h : dsum col j w = dsum col j w') : w = w' := by
  have a := mem_loc.1 hw
  have b := mem_loc.1 hw'
  have a0 := a 0; have a1 := a 1; have a2 := a 2
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  rw [dsum_eq, dsum_eq] at h
  funext c
  fin_cases c <;>
  · by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
      by_cases h2 : col 2 = .blank j <;>
      simp [rp, rm, h0, h1, h2] at hr a0 a1 a2 b0 b1 b2 h ⊢ <;> omega

/-- Fact (iii): with at least two level-`j` blanks, every value strictly between `dmin` and
`dmax` is the signed sum of two different fillings. -/
theorem two_fillings (hn : 2 ≤ n) (hr : 2 ≤ rp col j + rm col j) {t : ℤ}
    (ht1 : dmin n col j < t) (ht2 : t < dmax n col j) :
    ∃ w1 ∈ loc n col j, ∃ w2 ∈ loc n col j, w1 ≠ w2 ∧ dsum col j w1 = t ∧ dsum col j w2 = t := by
  rcases lt_or_ge 0 t with ht | ht
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k := ⟨t.toNat, by omega⟩
    by_cases hb : col 0 = .blank j ∧ col 1 = .blank j
    · obtain ⟨h0, h1⟩ := hb
      have hk : k < 2 * (n - 1) := by simp [dmax, rp, h0, h1] at ht2; omega
      refine ⟨mk col j (min k (n - 1)) (k - min k (n - 1)) 0,
        mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega),
        mk col j (k - min k (n - 1)) (min k (n - 1)) 0,
        mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega), ?_, ?_, ?_⟩
      · intro e
        have := congrFun e 0
        rw [mk_apply0 h0, mk_apply0 h0] at this
        omega
      · rw [dsum_mk]
        by_cases h2 : col 2 = .blank j <;> simp [h0, h1, h2] <;> omega
      · rw [dsum_mk]
        by_cases h2 : col 2 = .blank j <;> simp [h0, h1, h2] <;> omega
    · have h2 : col 2 = .blank j := by
        by_contra h2
        by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
          simp_all [rp, rm]
      have hk : k + 1 < n := by
        by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
          simp_all [dmax, rp] <;> omega
      refine ⟨mk col j k k 0, mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega),
        mk col j (k + 1) (k + 1) 1,
        mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega), ?_, ?_, ?_⟩
      · intro e
        have := congrFun e 2
        rw [mk_apply2 h2, mk_apply2 h2] at this
        omega
      · rw [dsum_mk]
        by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
          simp_all [dmax, rp] <;> omega
      · rw [dsum_mk]
        by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
          simp_all [dmax, rp] <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = -(k : ℤ) := ⟨t.natAbs, by omega⟩
    have h2 : col 2 = .blank j := by
      by_contra h2
      simp [dmin, rm, h2] at ht1
      omega
    have hk : k + 1 < n := by simp [dmin, rm, h2] at ht1; omega
    by_cases h0 : col 0 = .blank j
    · refine ⟨mk col j 0 0 k, mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega),
        mk col j 1 0 (k + 1),
        mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega), ?_, ?_, ?_⟩
      · intro e
        have := congrFun e 2
        rw [mk_apply2 h2, mk_apply2 h2] at this
        omega
      · rw [dsum_mk]; by_cases h1 : col 1 = .blank j <;> simp [h0, h1, h2]
      · rw [dsum_mk]; by_cases h1 : col 1 = .blank j <;> simp [h0, h1, h2]
    · have h1 : col 1 = .blank j := by
        by_contra h1
        simp [rp, rm, h0, h1, h2] at hr
      refine ⟨mk col j 0 0 k, mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega),
        mk col j 0 1 (k + 1),
        mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega), ?_, ?_, ?_⟩
      · intro e
        have := congrFun e 2
        rw [mk_apply2 h2, mk_apply2 h2] at this
        omega
      · rw [dsum_mk]; simp [h0, h1, h2]
      · rw [dsum_mk]; simp [h0, h1, h2]

/-- The filling of value `dmax` (addend digits `n-1`, sum digit `0`). -/
theorem dsum_wmax (hn : 1 ≤ n) : dsum col j (mk col j (n - 1) (n - 1) 0) = dmax n col j := by
  rw [dsum_mk]
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [dmax, rp, h0, h1, h2] <;> omega

/-- The filling of value `dmin` (addend digits `0`, sum digit `n-1`). -/
theorem dsum_wmin (hn : 1 ≤ n) : dsum col j (mk col j 0 0 (n - 1)) = dmin n col j := by
  rw [dsum_mk]
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [dmin, rm, h0, h1, h2] <;> omega

theorem dmin_le_dmax (hn : 1 ≤ n) : dmin n col j ≤ dmax n col j := by
  unfold dmin dmax rp rm
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [h0, h1, h2] <;> omega

/-- **Lemma 5**, first case: no filling lands in `[lo, hi]` when `x < lo - dmax` or
`x > hi - dmin`. -/
theorem lemma5_zero {lo hi x : ℤ} (h : x < lo - dmax n col j ∨ hi - dmin n col j < x) :
    hits n col j lo hi x = 0 := by
  rw [hits, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw ⟨h1, h2⟩
  have := dsum_bounds hw
  omega

/-- **Lemma 5**, second case: exactly one filling lands in `[lo, hi]` when `x = lo - dmax` or
`x = hi - dmin`. -/
theorem lemma5_edge (hn : 1 ≤ n) {lo hi x : ℤ} (hlh : lo ≤ hi)
    (h : x = lo - dmax n col j ∨ x = hi - dmin n col j) : hits n col j lo hi x = 1 := by
  rw [hits, Finset.card_eq_one]
  have hb := dmin_le_dmax (n := n) (col := col) (j := j) hn
  rcases h with h | h
  · refine ⟨mk col j (n - 1) (n - 1) 0, Finset.ext (fun w => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    have hm : mk col j (n - 1) (n - 1) 0 ∈ loc n col j :=
      mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    constructor
    · rintro ⟨hw, h1, -⟩
      have := dsum_bounds hw
      exact eq_of_dmax hw hm (by omega) (dsum_wmax hn)
    · rintro rfl
      refine ⟨hm, ?_⟩
      rw [dsum_wmax hn]
      omega
  · refine ⟨mk col j 0 0 (n - 1), Finset.ext (fun w => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    have hm : mk col j 0 0 (n - 1) ∈ loc n col j :=
      mk_mem (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
    constructor
    · rintro ⟨hw, -, h2⟩
      have := dsum_bounds hw
      exact eq_of_dmin hw hm (by omega) (dsum_wmin hn)
    · rintro rfl
      refine ⟨hm, ?_⟩
      rw [dsum_wmin hn]
      omega

theorem rp_rm_bound (hn : 2 ≤ n) (hr : 1 ≤ rp col j + rm col j) :
    (n : ℤ) - 1 ≤ dmax n col j - dmin n col j ∧
      (2 ≤ rp col j + rm col j → 2 * ((n : ℤ) - 1) ≤ dmax n col j - dmin n col j) := by
  unfold dmax dmin rp rm at *
  by_cases h0 : col 0 = .blank j <;> by_cases h1 : col 1 = .blank j <;>
    by_cases h2 : col 2 = .blank j <;> simp [h0, h1, h2] at hr ⊢ <;> omega

/-- **Lemma 5**, third case: at least two fillings land in `[lo, hi]` when
`lo - dmax < x < hi - dmin` and `r ≥ 2`, or `r = 1` and `lo < hi`. -/
theorem lemma5_two (hn : 2 ≤ n) {lo hi x : ℤ} (hlh : lo ≤ hi) (hx1 : lo - dmax n col j < x)
    (hx2 : x < hi - dmin n col j)
    (hr : 2 ≤ rp col j + rm col j ∨ (rp col j + rm col j = 1 ∧ lo < hi)) :
    2 ≤ hits n col j lo hi x := by
  rw [hits, Nat.succ_le_iff, Finset.one_lt_card]
  rcases hr with hr | ⟨hr, hlt⟩
  · have hb := (rp_rm_bound (col := col) (j := j) hn (by omega)).2 hr
    obtain ⟨w1, hw1, w2, hw2, hne, e1, e2⟩ :=
      two_fillings (t := max (lo - x) (dmin n col j + 1)) hn hr (by omega) (by omega)
    exact ⟨w1, Finset.mem_filter.2 ⟨hw1, by omega, by omega⟩,
      w2, Finset.mem_filter.2 ⟨hw2, by omega, by omega⟩, hne⟩
  · have hb := (rp_rm_bound (col := col) (j := j) hn (by omega)).1
    obtain ⟨w1, hw1, e1⟩ := exists_dsum (n := n) (col := col) (j := j)
      (t := max (lo - x) (dmin n col j)) (by omega) (by omega) (by omega)
    obtain ⟨w2, hw2, e2⟩ := exists_dsum (n := n) (col := col) (j := j)
      (t := min (hi - x) (dmax n col j)) (by omega) (by omega) (by omega)
    refine ⟨w1, Finset.mem_filter.2 ⟨hw1, by omega, by omega⟩,
      w2, Finset.mem_filter.2 ⟨hw2, by omega, by omega⟩, fun e => ?_⟩
    rw [e] at e1
    omega

/-- With no level-`j` blank, `d(w) = 0` for every filling. -/
theorem dmin_dmax_zero (hr : rp col j + rm col j = 0) : dmin n col j = 0 ∧ dmax n col j = 0 := by
  unfold dmin dmax
  simp [show rm col j = 0 by omega, show rp col j = 0 by omega]

/-- **Lemma 5**, last case: exactly one filling lands in `[lo, hi]` when
`lo - dmax < x < hi - dmin` and `r = 0`, or `r = 1` and `lo = hi`. -/
theorem lemma5_one (hn : 2 ≤ n) {lo hi x : ℤ} (hx1 : lo - dmax n col j < x)
    (hx2 : x < hi - dmin n col j)
    (hr : rp col j + rm col j = 0 ∨ (rp col j + rm col j = 1 ∧ lo = hi)) :
    hits n col j lo hi x = 1 := by
  have hr1 : rp col j + rm col j ≤ 1 := by omega
  have key : ∃ t, dmin n col j ≤ t ∧ t ≤ dmax n col j ∧ lo ≤ x + t ∧ x + t ≤ hi ∧
      ∀ w ∈ loc n col j, lo ≤ x + dsum col j w → x + dsum col j w ≤ hi → dsum col j w = t := by
    rcases hr with hr | ⟨hr, hlh⟩
    · have hz := dmin_dmax_zero (n := n) hr
      refine ⟨0, by omega, by omega, by omega, by omega, fun w hw _ _ => ?_⟩
      have := dsum_bounds hw
      omega
    · refine ⟨lo - x, by omega, by omega, by omega, by omega, fun w _ h1 h2 => by omega⟩
  obtain ⟨t, ht1, ht2, ht3, ht4, hall⟩ := key
  obtain ⟨w, hw, e⟩ := exists_dsum (n := n) (col := col) (j := j) (by omega) ht1 ht2
  rw [hits, Finset.card_eq_one]
  refine ⟨w, Finset.ext (fun w' => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hw', h1, h2⟩
    exact eq_of_dsum_eq hr1 hw' hw (by rw [hall w' hw' h1 h2, e])
  · rintro rfl
    exact ⟨hw, by omega, by omega⟩

/-- **Lemma 5** of the note (finite end points `lo ≤ hi`): the capped number of local fillings
with `lo ≤ x + d(w) ≤ hi`. -/
theorem lemma5 (hn : 2 ≤ n) {lo hi : ℤ} (hlh : lo ≤ hi) (x : ℤ) :
    min 2 (hits n col j lo hi x) =
      if x < lo - dmax n col j ∨ hi - dmin n col j < x then 0
      else if x = lo - dmax n col j ∨ x = hi - dmin n col j then 1
      else if 2 ≤ rp col j + rm col j ∨ (rp col j + rm col j = 1 ∧ lo < hi) then 2 else 1 := by
  split_ifs with h1 h2 h3
  · rw [lemma5_zero h1]; rfl
  · rw [lemma5_edge (by omega) hlh h2]; rfl
  · have hx1 : lo - dmax n col j < x := by omega
    have hx2 : x < hi - dmin n col j := by omega
    have := lemma5_two hn hlh hx1 hx2 h3
    omega
  · have hx1 : lo - dmax n col j < x := by omega
    have hx2 : x < hi - dmin n col j := by omega
    have hr : rp col j + rm col j = 0 ∨ (rp col j + rm col j = 1 ∧ lo = hi) := by omega
    rw [lemma5_one hn hx1 hx2 hr]; rfl

theorem rp_le : rp col j ≤ 2 := by unfold rp; split_ifs <;> omega

theorem rm_le : rm col j ≤ 1 := by unfold rm; split_ifs <;> omega

/-- With a blank, `dmin < dmax`; without one, `dmin = dmax = 0`. -/
theorem dmin_lt_dmax (hn : 2 ≤ n) (hr : 1 ≤ rp col j + rm col j) : dmin n col j < dmax n col j := by
  have h1 := rp_le (col := col) (j := j)
  have h2 := rm_le (col := col) (j := j)
  unfold dmin dmax
  rcases (show rp col j = 0 ∨ rp col j = 1 ∨ rp col j = 2 by omega) with h | h | h <;>
    rcases (show rm col j = 0 ∨ rm col j = 1 by omega) with h' | h' <;>
    simp only [h, h'] at hr ⊢ <;> push_cast <;> omega

/-- `hits` with `hi = +∞`. -/
def hitsTop (n : ℕ) (col : Col) (j : ℕ) (lo x : ℤ) : ℕ :=
  ((loc n col j).filter (fun w => lo ≤ x + dsum col j w)).card

/-- `hits` with `lo = -∞`. -/
def hitsBot (n : ℕ) (col : Col) (j : ℕ) (hi x : ℤ) : ℕ :=
  ((loc n col j).filter (fun w => x + dsum col j w ≤ hi)).card

/-- **Lemma 5** with `hi = +∞`. -/
theorem lemma5_top (hn : 2 ≤ n) (lo x : ℤ) :
    min 2 (hitsTop n col j lo x) =
      if x < lo - dmax n col j then 0
      else if x = lo - dmax n col j then 1
      else if 1 ≤ rp col j + rm col j then 2 else 1 := by
  set hi := max lo (x + dmax n col j) with hhi
  have e : hitsTop n col j lo x = hits n col j lo hi x := by
    unfold hitsTop hits
    congr 1
    apply Finset.filter_congr
    intro w hw
    have := dsum_bounds hw
    constructor
    · intro h; exact ⟨h, le_max_of_le_right (by omega)⟩
    · intro h; exact h.1
  have h1 : lo ≤ hi := le_max_left _ _
  have h2 : x + dmax n col j ≤ hi := le_max_right _ _
  have h3 : hi = lo ∨ hi = x + dmax n col j := max_choice _ _
  have hb := dmin_le_dmax (n := n) (col := col) (j := j) (by omega)
  have hlt : 1 ≤ rp col j + rm col j → dmin n col j < dmax n col j := dmin_lt_dmax hn
  have hz : rp col j + rm col j = 0 → dmin n col j = 0 ∧ dmax n col j = 0 := dmin_dmax_zero
  rw [e, lemma5 hn h1 x]
  clear_value hi
  split_ifs <;> omega

/-- **Lemma 5** with `lo = -∞`. -/
theorem lemma5_bot (hn : 2 ≤ n) (hi x : ℤ) :
    min 2 (hitsBot n col j hi x) =
      if hi - dmin n col j < x then 0
      else if x = hi - dmin n col j then 1
      else if 1 ≤ rp col j + rm col j then 2 else 1 := by
  set lo := min hi (x + dmin n col j) with hlo
  have e : hitsBot n col j hi x = hits n col j lo hi x := by
    unfold hitsBot hits
    congr 1
    apply Finset.filter_congr
    intro w hw
    have := dsum_bounds hw
    constructor
    · intro h; exact ⟨min_le_of_right_le (by omega), h⟩
    · intro h; exact h.2
  have h1 : lo ≤ hi := min_le_left _ _
  have h2 : lo ≤ x + dmin n col j := min_le_right _ _
  have h3 : lo = hi ∨ lo = x + dmin n col j := min_choice _ _
  have hb := dmin_le_dmax (n := n) (col := col) (j := j) (by omega)
  have hlt : 1 ≤ rp col j + rm col j → dmin n col j < dmax n col j := dmin_lt_dmax hn
  have hz : rp col j + rm col j = 0 → dmin n col j = 0 ∧ dmax n col j = 0 := dmin_dmax_zero
  rw [e, lemma5 hn h1 x]
  clear_value lo
  split_ifs <;> omega

/-- **Lemma 5** with `lo = -∞` and `hi = +∞`: all local fillings. -/
theorem lemma5_all (hn : 2 ≤ n) : min 2 (loc n col j).card = if 1 ≤ rp col j + rm col j then 2 else 1 := by
  have e : (loc n col j).card = hits n col j (dmin n col j) (dmax n col j) 0 := by
    unfold hits
    rw [Finset.filter_true_of_mem]
    intro w hw
    have := dsum_bounds hw
    constructor <;> omega
  have hb := dmin_le_dmax (n := n) (col := col) (j := j) (by omega)
  have hlt : 1 ≤ rp col j + rm col j → dmin n col j < dmax n col j := dmin_lt_dmax hn
  have hz : rp col j + rm col j = 0 → dmin n col j = 0 ∧ dmax n col j = 0 := dmin_dmax_zero
  rw [e, lemma5 hn hb 0]
  split_ifs <;> omega

end Lemma5

/-! ## Lemma 6: the behaviour of a column is a step function with few pieces -/

section Lemma6

variable {n : ℕ} {col : Col}

/-- The behaviour of a column, as a map on states, for every integer `x` (the note's
`T_j(β_j(x))`): the new level-`j` state when the cells given at level `j` have signed sum `x`.
(`B n col 0` is not used.) -/
def B (n : ℕ) (col : Col) : (j : ℕ) → ℤ → Q j → Q j
  | 0, _, c => c
  | 1, x, g => fun c1 => cap (∑ w ∈ loc n col 1, ∑ c : Q 0,
      if x + dsum col 1 w = (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ)
      then (g c).val else 0)
  | j + 2, x, g => fun q1 => cap (∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
      if B n col (j + 1) (x + dsum col (j + 2) w) q0 = q1 then (g q0).val else 0)

/-- **Lemma 4** with the behaviours: `step_j(g, i, u) = T_j(β_j(x(u)))(g)`. -/
theorem step_eq_B : ∀ (j : ℕ) (g : Q (j + 1)) (u : Vec),
    step n (j + 1) g col u = B n col (j + 1) (xsum col (j + 1) u) g
  | 0, g, u => by
    funext c1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => ?_))
    have e : allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1) ↔
        xsum col 1 u + dsum col 1 w
          = (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) := by
      rw [allows_iff_xsum, xsum_upd]
    by_cases ha : allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
    · rw [if_pos ha, if_pos (e.1 ha)]
    · rw [if_neg ha, if_neg (fun h' => ha (e.2 h'))]
  | j + 1, g, u => by
    funext q1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun q0 _ => ?_))
    rw [step_eq_B j q0 (upd col (j + 2) u w), xsum_upd]

/-- The carry test as a function of `e` (the note's `χ`), as a table of booleans. -/
def chi (n : ℕ) (x : ℤ) : Q 0 → Q 0 → Bool := fun c c1 =>
  decide (x = (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ))

/-- `F` changes its value only at points of `S`: `F x = F (x - 1)` for `x ∉ S`. So `F` is
constant on at most `|S| + 1` intervals ("pieces"). -/
def ChangesIn {β : Type*} (F : ℤ → β) (S : Finset ℤ) : Prop := ∀ x, x ∉ S → F x = F (x - 1)

theorem sum_by_value {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (g : α → β)
    (h : β → ℕ) : ∑ a ∈ s, h (g a) = ∑ b, (s.filter (fun a => g a = b)).card * h b := by
  rw [← Finset.sum_fiberwise s g (fun a => h (g a))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]), Finset.sum_const,
    smul_eq_mul]

/-- A capped sum of a function of `g a` only depends on the capped sizes of the fibres. -/
theorem cap_sum_by_value {α β : Type*} [Fintype β] [DecidableEq β] (s : Finset α) (g1 g2 : α → β)
    (h : β → ℕ) (hc : ∀ b, min 2 (s.filter (fun a => g1 a = b)).card
      = min 2 (s.filter (fun a => g2 a = b)).card) :
    min 2 (∑ a ∈ s, h (g1 a)) = min 2 (∑ a ∈ s, h (g2 a)) := by
  rw [sum_by_value s g1 h, sum_by_value s g2 h,
    ← cap_sum Finset.univ (fun b => (s.filter (fun a => g1 a = b)).card) h,
    ← cap_sum Finset.univ (fun b => (s.filter (fun a => g2 a = b)).card) h]
  simp only [hc]

theorem B_one_det {x y : ℤ}
    (h : ∀ b, min 2 ((loc n col 1).filter (fun w => chi n (x + dsum col 1 w) = b)).card
      = min 2 ((loc n col 1).filter (fun w => chi n (y + dsum col 1 w) = b)).card) :
    B n col 1 x = B n col 1 y := by
  funext g c1
  apply Fin.ext
  have e : ∀ z : ℤ, ((B n col 1 z g) c1).val = min 2 (∑ w ∈ loc n col 1,
      (fun b : Q 0 → Q 0 → Bool => ∑ c : Q 0, if b c c1 = true then (g c).val else 0)
        (chi n (z + dsum col 1 w))) := by
    intro z
    show min 2 _ = _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => ?_))
    simp [chi]
  rw [e x, e y]
  exact cap_sum_by_value (loc n col 1) (fun w => chi n (x + dsum col 1 w))
    (fun w => chi n (y + dsum col 1 w))
    (fun b => ∑ c : Q 0, if b c c1 = true then (g c).val else 0) h

theorem B_succ_det {j : ℕ} {x y : ℤ}
    (h : ∀ b, min 2 ((loc n col (j + 2)).filter
        (fun w => B n col (j + 1) (x + dsum col (j + 2) w) = b)).card
      = min 2 ((loc n col (j + 2)).filter
        (fun w => B n col (j + 1) (y + dsum col (j + 2) w) = b)).card) :
    B n col (j + 2) x = B n col (j + 2) y := by
  funext g q1
  apply Fin.ext
  exact cap_sum_by_value (loc n col (j + 2)) (fun w => B n col (j + 1) (x + dsum col (j + 2) w))
    (fun w => B n col (j + 1) (y + dsum col (j + 2) w))
    (fun b => ∑ q0 : Q (j + 1), if b q0 = q1 then (g q0).val else 0) h

theorem cap_card_eq {α : Type*} {s t : Finset α} (h1 : s.Nonempty ↔ t.Nonempty)
    (h2 : (∃ a ∈ s, ∃ b ∈ s, a ≠ b) ↔ (∃ a ∈ t, ∃ b ∈ t, a ≠ b)) :
    min 2 s.card = min 2 t.card := by
  have a : 0 < s.card ↔ 0 < t.card := by rw [Finset.card_pos, Finset.card_pos]; exact h1
  have b : 1 < s.card ↔ 1 < t.card := by rw [Finset.one_lt_card, Finset.one_lt_card]; exact h2
  by_cases hs : 1 < s.card
  · have := b.1 hs; omega
  · by_cases hs0 : 0 < s.card
    · have := a.1 hs0
      have : ¬ 1 < t.card := fun h => hs (b.2 h)
      omega
    · have : ¬ 0 < t.card := fun h => hs0 (a.2 h)
      omega

section Shift

variable {j : ℕ} {β : Type*} [DecidableEq β]

/-- Some filling lands on the value `b`, read off the signed sums. -/
theorem nonempty_iff (hn : 1 ≤ n) (F : ℤ → β) (y : ℤ) (b : β) :
    ((loc n col j).filter (fun w => F (y + dsum col j w) = b)).Nonempty ↔
      ∃ t, dmin n col j ≤ t ∧ t ≤ dmax n col j ∧ F (y + t) = b := by
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_filter] at hw
    have := dsum_bounds hw.1
    exact ⟨_, this.1, this.2, hw.2⟩
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨w, hw, e⟩ := exists_dsum (n := n) (col := col) (j := j) hn h1 h2
    exact ⟨w, Finset.mem_filter.2 ⟨hw, by rw [e]; exact h3⟩⟩

/-- Two different fillings land on the value `b`: at two different signed sums, or (with at
least two blanks) at one signed sum strictly between `dmin` and `dmax`. -/
theorem pair_iff (hn : 2 ≤ n) (F : ℤ → β) (y : ℤ) (b : β) :
    (∃ w1 ∈ (loc n col j).filter (fun w => F (y + dsum col j w) = b),
      ∃ w2 ∈ (loc n col j).filter (fun w => F (y + dsum col j w) = b), w1 ≠ w2) ↔
      ((∃ t t', dmin n col j ≤ t ∧ t < t' ∧ t' ≤ dmax n col j ∧ F (y + t) = b ∧ F (y + t') = b) ∨
        (2 ≤ rp col j + rm col j ∧
          ∃ t, dmin n col j < t ∧ t < dmax n col j ∧ F (y + t) = b)) := by
  constructor
  · rintro ⟨w1, hw1, w2, hw2, hne⟩
    rw [Finset.mem_filter] at hw1 hw2
    have b1 := dsum_bounds hw1.1
    have b2 := dsum_bounds hw2.1
    rcases lt_trichotomy (dsum col j w1) (dsum col j w2) with h | h | h
    · exact Or.inl ⟨_, _, b1.1, h, b2.2, hw1.2, hw2.2⟩
    · refine Or.inr ⟨?_, dsum col j w1, ?_, ?_, hw1.2⟩
      · by_contra hr
        exact hne (eq_of_dsum_eq (by omega) hw1.1 hw2.1 h)
      · rcases lt_or_eq_of_le b1.1 with h' | h'
        · exact h'
        · exact absurd (eq_of_dmin hw1.1 hw2.1 h'.symm (by rw [← h]; exact h'.symm)) hne
      · rcases lt_or_eq_of_le b1.2 with h' | h'
        · exact h'
        · exact absurd (eq_of_dmax hw1.1 hw2.1 h' (by rw [← h]; exact h')) hne
    · exact Or.inl ⟨_, _, b2.1, h, b1.2, hw2.2, hw1.2⟩
  · rintro (⟨t, t', h1, h2, h3, h4, h5⟩ | ⟨hr, t, h1, h2, h3⟩)
    · obtain ⟨w1, hw1, e1⟩ := exists_dsum (n := n) (col := col) (j := j) (by omega) h1 (by omega)
      obtain ⟨w2, hw2, e2⟩ := exists_dsum (n := n) (col := col) (j := j) (by omega) (by omega) h3
      refine ⟨w1, Finset.mem_filter.2 ⟨hw1, by rw [e1]; exact h4⟩, w2,
        Finset.mem_filter.2 ⟨hw2, by rw [e2]; exact h5⟩, fun e => ?_⟩
      rw [e] at e1
      omega
    · obtain ⟨w1, hw1, w2, hw2, hne, e1, e2⟩ := two_fillings hn hr h1 h2
      exact ⟨w1, Finset.mem_filter.2 ⟨hw1, by rw [e1]; exact h3⟩, w2,
        Finset.mem_filter.2 ⟨hw2, by rw [e2]; exact h3⟩, hne⟩

theorem shift_one {F : ℤ → β} {x D U : ℤ} {b : β} (hDU : D ≤ U)
    (l0 : F (x - 1 + D) = F (x + D)) (r0 : F (x + U - 1) = F (x + U)) :
    (∃ t, D ≤ t ∧ t ≤ U ∧ F (x + t) = b) ↔ (∃ t, D ≤ t ∧ t ≤ U ∧ F (x - 1 + t) = b) := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    rcases lt_or_eq_of_le h2 with h | h
    · exact ⟨t + 1, by omega, by omega, by rw [show x - 1 + (t + 1) = x + t by omega]; exact h3⟩
    · exact ⟨U, hDU, le_rfl, by rw [show x - 1 + U = x + U - 1 by omega, r0, ← h]; exact h3⟩
  · rintro ⟨t, h1, h2, h3⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact ⟨t - 1, by omega, by omega, by rw [show x + (t - 1) = x - 1 + t by omega]; exact h3⟩
    · exact ⟨D, le_rfl, hDU, by rw [← l0, h]; exact h3⟩

theorem shift_two {F : ℤ → β} {x D U : ℤ} {b : β} {R : Prop} (hR : R → D + 2 ≤ U)
    (l0 : F (x - 1 + D) = F (x + D)) (l1 : F (x + D) = F (x + D + 1))
    (r0 : F (x + U - 1) = F (x + U)) (r1 : F (x + U - 2) = F (x + U - 1)) :
    ((∃ t t', D ≤ t ∧ t < t' ∧ t' ≤ U ∧ F (x + t) = b ∧ F (x + t') = b) ∨
        (R ∧ ∃ t, D < t ∧ t < U ∧ F (x + t) = b)) ↔
      ((∃ t t', D ≤ t ∧ t < t' ∧ t' ≤ U ∧ F (x - 1 + t) = b ∧ F (x - 1 + t') = b) ∨
        (R ∧ ∃ t, D < t ∧ t < U ∧ F (x - 1 + t) = b)) := by
  constructor
  · rintro (⟨t, t', h1, h2, h3, h4, h5⟩ | ⟨hr, t, h1, h2, h3⟩)
    · left
      rcases lt_or_eq_of_le h3 with h | h
      · exact ⟨t + 1, t' + 1, by omega, by omega, by omega,
          by rw [show x - 1 + (t + 1) = x + t by omega]; exact h4,
          by rw [show x - 1 + (t' + 1) = x + t' by omega]; exact h5⟩
      · rcases lt_or_eq_of_le (show t + 1 ≤ t' by omega) with h' | h'
        · exact ⟨t + 1, U, by omega, by omega, le_rfl,
            by rw [show x - 1 + (t + 1) = x + t by omega]; exact h4,
            by rw [show x - 1 + U = x + U - 1 by omega, r0, ← h]; exact h5⟩
        · refine ⟨U - 1, U, by omega, by omega, le_rfl, ?_, ?_⟩
          · rw [show x - 1 + (U - 1) = x + U - 2 by omega, r1, show x + U - 1 = x + t by omega]
            exact h4
          · rw [show x - 1 + U = x + t by omega]; exact h4
    · right
      refine ⟨hr, ?_⟩
      have := hR hr
      rcases lt_or_eq_of_le (show t + 1 ≤ U by omega) with h | h
      · exact ⟨t + 1, by omega, h, by rw [show x - 1 + (t + 1) = x + t by omega]; exact h3⟩
      · refine ⟨t, h1, h2, ?_⟩
        rw [show x - 1 + t = x + U - 2 by omega, r1, show x + U - 1 = x + t by omega]
        exact h3
  · rintro (⟨t, t', h1, h2, h3, h4, h5⟩ | ⟨hr, t, h1, h2, h3⟩)
    · left
      rcases lt_or_eq_of_le h1 with h | h
      · exact ⟨t - 1, t' - 1, by omega, by omega, by omega,
          by rw [show x + (t - 1) = x - 1 + t by omega]; exact h4,
          by rw [show x + (t' - 1) = x - 1 + t' by omega]; exact h5⟩
      · rcases lt_or_eq_of_le (show D + 1 ≤ t' by omega) with h' | h'
        · exact ⟨D, t' - 1, le_rfl, by omega, by omega,
            by rw [← l0, h]; exact h4,
            by rw [show x + (t' - 1) = x - 1 + t' by omega]; exact h5⟩
        · refine ⟨D, D + 1, le_rfl, by omega, by omega, by rw [← l0, h]; exact h4, ?_⟩
          rw [show x + (D + 1) = x + D + 1 by omega, ← l1, ← l0, h]
          exact h4
    · right
      refine ⟨hr, ?_⟩
      have := hR hr
      rcases lt_or_eq_of_le (show D + 1 ≤ t by omega) with h | h
      · exact ⟨t - 1, by omega, by omega, by rw [show x + (t - 1) = x - 1 + t by omega]; exact h3⟩
      · refine ⟨D + 1, by omega, by omega, ?_⟩
        rw [show x + (D + 1) = x + D + 1 by omega, ← l1, show x + D = x - 1 + t by omega]
        exact h3

/-- The capped number of fillings landing on each value does not change between `x - 1` and `x`
if `F` does not change near the two ends of the window `[x + dmin, x + dmax]`. -/
theorem cap_shift (hn : 2 ≤ n) (F : ℤ → β) (x : ℤ) (b : β)
    (l0 : F (x - 1 + dmin n col j) = F (x + dmin n col j))
    (l1 : F (x + dmin n col j) = F (x + dmin n col j + 1))
    (r0 : F (x + dmax n col j - 1) = F (x + dmax n col j))
    (r1 : F (x + dmax n col j - 2) = F (x + dmax n col j - 1)) :
    min 2 ((loc n col j).filter (fun w => F (x + dsum col j w) = b)).card
      = min 2 ((loc n col j).filter (fun w => F (x - 1 + dsum col j w) = b)).card := by
  have hDU : dmin n col j ≤ dmax n col j := dmin_le_dmax (by omega)
  apply cap_card_eq
  · rw [nonempty_iff (by omega), nonempty_iff (by omega)]
    exact shift_one hDU l0 r0
  · rw [pair_iff hn, pair_iff hn]
    exact shift_two (fun hr => by
      have := (rp_rm_bound (col := col) (j := j) hn (by omega)).2 hr
      omega) l0 l1 r0 r1

end Shift

/-- The change points at level `j`, from those at level `j - 1`: unchanged if the column has no
level-`j` blank, otherwise four near each old one. -/
def nextS (n : ℕ) (col : Col) (j : ℕ) (S : Finset ℤ) : Finset ℤ :=
  if rp col j + rm col j = 0 then S
  else S.image (· - dmin n col j) ∪ S.image (· - dmin n col j - 1) ∪ S.image (· - dmax n col j)
    ∪ S.image (· - dmax n col j + 1)

theorem card_nextS (j : ℕ) (S : Finset ℤ) :
    (nextS n col j S).card ≤ (if rp col j + rm col j = 0 then 1 else 4) * S.card := by
  unfold nextS
  split_ifs
  · simp
  · refine le_trans (Finset.card_union_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_union_le _ _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) ?_
    have := Finset.card_image_le (s := S) (f := (· - dmin n col j))
    have := Finset.card_image_le (s := S) (f := (· - dmin n col j - 1))
    have := Finset.card_image_le (s := S) (f := (· - dmax n col j))
    have := Finset.card_image_le (s := S) (f := (· - dmax n col j + 1))
    omega

/-- One level up: if the behaviour of level `j - 1` changes only in `S`, and the behaviour of
level `j` is determined by the capped counts, then it changes only in `nextS`. -/
theorem changes_next {β γ : Type*} [DecidableEq β] (hn : 2 ≤ n) {j : ℕ} {F : ℤ → β}
    {G : ℤ → γ} {S : Finset ℤ} (hF : ChangesIn F S)
    (hG : ∀ x y, (∀ b, min 2 ((loc n col j).filter (fun w => F (x + dsum col j w) = b)).card
      = min 2 ((loc n col j).filter (fun w => F (y + dsum col j w) = b)).card) → G x = G y) :
    ChangesIn G (nextS n col j S) := by
  intro x hx
  apply hG
  intro b
  unfold nextS at hx
  split_ifs at hx with hr
  · have hz := dmin_dmax_zero (n := n) (col := col) (j := j) hr
    have hFx := hF x hx
    have e : (loc n col j).filter (fun w => F (x + dsum col j w) = b)
        = (loc n col j).filter (fun w => F (x - 1 + dsum col j w) = b) := by
      apply Finset.filter_congr
      intro w hw
      have := dsum_bounds hw
      rw [show x + dsum col j w = x by omega, show x - 1 + dsum col j w = x - 1 by omega, hFx]
    rw [e]
  · simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
    apply cap_shift hn F x b
    · have := hF (x + dmin n col j) (fun h => h1 _ h (by omega))
      rw [this]; congr 1; omega
    · have := hF (x + dmin n col j + 1) (fun h => h2 _ h (by omega))
      rw [this]; congr 1; omega
    · exact (hF (x + dmax n col j) (fun h => h3 _ h (by omega))).symm
    · have := hF (x + dmax n col j - 1) (fun h => h4 _ h (by omega))
      rw [this]; congr 1; omega

/-- The change points of the carry test: `-1, 0, 1, n - 1, n, n + 1`. -/
theorem chi_changes : ChangesIn (chi n) ({-1, 0, 1, (n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1} : Finset ℤ) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  funext c c1
  fin_cases c <;> fin_cases c1 <;> simp [chi] <;> omega

/-- The change points of the behaviour at each level. -/
def Sset (n : ℕ) (col : Col) : ℕ → Finset ℤ
  | 0 => {-1, 0, 1, (n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1}
  | j + 1 => nextS n col (j + 1) (Sset n col j)

theorem B_changes (hn : 2 ≤ n) : ∀ j : ℕ, ChangesIn (B n col (j + 1)) (Sset n col (j + 1))
  | 0 => changes_next hn chi_changes (fun x y h => B_one_det h)
  | j + 1 => changes_next hn (B_changes hn j) (fun x y h => B_succ_det h)

/-- The number of levels `1..j` with a blank in the column. -/
def nblank (col : Col) : ℕ → ℕ
  | 0 => 0
  | j + 1 => nblank col j + (if rp col (j + 1) + rm col (j + 1) = 0 then 0 else 1)

theorem card_Sset : ∀ j : ℕ, (Sset n col j).card ≤ 6 * 4 ^ nblank col j
  | 0 => by
    show ({-1, 0, 1, (n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1} : Finset ℤ).card ≤ 6 * 4 ^ 0
    have a1 := Finset.card_insert_le (-1 : ℤ) ({0, 1, (n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1} : Finset ℤ)
    have a2 := Finset.card_insert_le (0 : ℤ) ({1, (n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1} : Finset ℤ)
    have a3 := Finset.card_insert_le (1 : ℤ) ({(n : ℤ) - 1, (n : ℤ), (n : ℤ) + 1} : Finset ℤ)
    have a4 := Finset.card_insert_le ((n : ℤ) - 1) ({(n : ℤ), (n : ℤ) + 1} : Finset ℤ)
    have a5 := Finset.card_insert_le (n : ℤ) ({(n : ℤ) + 1} : Finset ℤ)
    rw [Finset.card_singleton] at a5
    omega
  | j + 1 => by
    have ih := card_Sset j
    have hc := card_nextS (n := n) (col := col) (j + 1) (Sset n col j)
    show (nextS n col (j + 1) (Sset n col j)).card ≤ 6 * 4 ^ (nblank col j +
      (if rp col (j + 1) + rm col (j + 1) = 0 then 0 else 1))
    split_ifs at hc ⊢ with hr
    · simpa using le_trans hc (by simpa using ih)
    · rw [pow_succ]
      calc (nextS n col (j + 1) (Sset n col j)).card ≤ 4 * (Sset n col j).card := hc
        _ ≤ 4 * (6 * 4 ^ nblank col j) := Nat.mul_le_mul_left 4 ih
        _ = 6 * (4 ^ nblank col j * 4) := by omega

/-- The cells that are blanks of a level in `1..j`. -/
noncomputable def cellsUpTo (col : Col) (j : ℕ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun c => ∃ i ∈ Finset.Icc 1 j, col c = .blank i)

theorem nblank_le_cells : ∀ j : ℕ, nblank col j ≤ (cellsUpTo col j).card
  | 0 => by simp [nblank]
  | j + 1 => by
    have ih := nblank_le_cells j
    have hsub : cellsUpTo col j ⊆ cellsUpTo col (j + 1) := by
      intro c hc
      simp only [cellsUpTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hc ⊢
      obtain ⟨i, hi, h⟩ := hc
      exact ⟨i, by omega, h⟩
    show nblank col j + (if rp col (j + 1) + rm col (j + 1) = 0 then 0 else 1) ≤ _
    split_ifs with hr
    · exact le_trans (by simpa using ih) (Finset.card_le_card hsub)
    · obtain ⟨c, hc⟩ : ∃ c, col c = .blank (j + 1) := by
        by_contra hno
        push Not at hno
        simp [rp, rm, hno] at hr
      have hlt : cellsUpTo col j ⊂ cellsUpTo col (j + 1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => ?_⟩
        have : c ∈ cellsUpTo col (j + 1) := by
          simp only [cellsUpTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
          exact ⟨j + 1, by omega, hc⟩
        rw [← e] at this
        simp only [cellsUpTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at this
        obtain ⟨i, hi, h⟩ := this
        rw [hc] at h
        injection h with h
        omega
      have := Finset.card_lt_card hlt
      omega

theorem nblank_le_three (j : ℕ) : nblank col j ≤ 3 := by
  refine le_trans (nblank_le_cells j) ?_
  have := Finset.card_le_card (Finset.subset_univ (cellsUpTo col j))
  simpa using this

/-- **Lemma 6** (with the bound 385 in place of the note's 469): for every column and every level
`j ≥ 1`, the behaviour `x ↦ T_j(β_j(x))` changes its value at no more than 384 integers, so it is
constant on at most 385 intervals. -/
theorem lemma6 (hn : 2 ≤ n) (j : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ 384 ∧ ∀ x, x ∉ S → B n col (j + 1) x = B n col (j + 1) (x - 1) := by
  refine ⟨Sset n col (j + 1), le_trans (card_Sset (j + 1)) ?_, B_changes hn j⟩
  have := nblank_le_three (col := col) (j + 1)
  calc 6 * 4 ^ nblank col (j + 1) ≤ 6 * 4 ^ 3 :=
        Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by omega) this)
    _ = 384 := by rfl

end Lemma6

end Bookworm
