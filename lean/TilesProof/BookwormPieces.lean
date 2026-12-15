import TilesProof.BookwormDigitFree
import TilesProof.BookwormExamples
import Mathlib.Data.Int.Interval

/-!
# Sections 5.4 and 5.5 of `bookworm_in_p.md`: the size of the numbers, and the algorithm that
never tries digits (Theorem A, correctness)

* The size of the numbers (the remark after Lemma 6): the behaviour `B n col (j + 1)` is
  constant on `x ≤ -2n` and on `x ≥ 2n` (`B_low`, `B_high`), so it changes value only at
  integers in `(-2n, 2n]` (`change_window`), and Lemma 6 holds with all change points there
  (`lemma6_window`). The induction goes through the range `[Dmin_j, Dmax_j]` of the signed sum
  of the blanks of levels `1..j` (`B_const_low`, `B_const_high`).
* The Corollary of Lemma 4 and steps 2 and 3 of Section 5.5: after a column, the reachable
  states of the level-`(k-1)` machine are the images of the previous ones under the behaviour
  at the integers of the window `x_i + [dmin, dmax]` (`image_step_eq`), and one integer per
  piece is enough (`reps`, `image_Icc_eq`, `reachB_eq`, `decideB_iff`).
* Step 1 of Section 5.5, the behaviours without trying digits (`Bdf`, `Bdf_eq`): level 1 from
  the capped counts `cap(f(t))` of Lemma 5 (`capf`, `B1df`); each next level from the previous
  one read at the representatives of its pieces in the window and the integers just after them
  (`cntDF`: Lemma 5 for the pieces; `Bnext`). The algorithm `decideDF` built on them never
  enumerates the fillings of a column, and it answers the level-`k` question (`decideDF_iff`).
* Examples in base `10^18` (`bigBase_ex4`, `bigBase_ex2`, `bigBase_level3`): the kernel runs
  `decideDF` at levels 2 and 3.

Not formalized: the running time (Lean has no cost model; `decideDF` also recomputes the lower
levels instead of storing their pieces), and the merging of neighbouring pieces with equal
values.
-/

namespace Bookworm

open Finset

section Size

variable {n : ℕ} {col : Col}

/-- `Dmax_j`: the largest signed sum of the blanks of levels `1..j` of the column. -/
def Dmax (n : ℕ) (col : Col) : ℕ → ℤ
  | 0 => 0
  | j + 1 => Dmax n col j + dmax n col (j + 1)

/-- `Dmin_j`: the smallest signed sum of the blanks of levels `1..j` of the column. -/
def Dmin (n : ℕ) (col : Col) : ℕ → ℤ
  | 0 => 0
  | j + 1 => Dmin n col j + dmin n col (j + 1)

theorem Dmax_succ (j : ℕ) : Dmax n col (j + 1) = Dmax n col j + dmax n col (j + 1) := rfl

theorem Dmin_succ (j : ℕ) : Dmin n col (j + 1) = Dmin n col j + dmin n col (j + 1) := rfl

/-- `n c' - c` lies in `[-1, n]`. -/
theorem carry_range (c c1 : Q 0) :
    -1 ≤ (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) ∧
      (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) ≤ n := by
  have h1 : Fin.val (n := 2) c < 2 := Fin.isLt (n := 2) c
  have h2 : Fin.val (n := 2) c1 < 2 := Fin.isLt (n := 2) c1
  have a : (0 : ℤ) ≤ (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) := Int.mul_nonneg (by omega) (by omega)
  have b : (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) ≤ (n : ℤ) * 1 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- Below the range, the behaviour is constant. -/
theorem B_const_low : ∀ (j : ℕ) {x y : ℤ}, x + Dmax n col (j + 1) ≤ -2 →
    y + Dmax n col (j + 1) ≤ -2 → B n col (j + 1) x = B n col (j + 1) y
  | 0, x, y, hx, hy => by
    have key : ∀ z : ℤ, z + Dmax n col 1 ≤ -2 → B n col 1 z = fun _ _ => cap 0 := by
      intro z hz
      have hz' : z + (0 + dmax n col 1) ≤ -2 := hz
      funext g c1
      show cap _ = cap 0
      congr 1
      refine Finset.sum_eq_zero (fun w hw => Finset.sum_eq_zero (fun c _ => ?_))
      have h1 := (dsum_bounds hw).2
      have h2 := (carry_range (n := n) c c1).1
      exact if_neg (by omega)
    rw [key x hx, key y hy]
  | j + 1, x, y, hx, hy => by
    have hx' : x + (Dmax n col (j + 1) + dmax n col (j + 2)) ≤ -2 := hx
    have hy' : y + (Dmax n col (j + 1) + dmax n col (j + 2)) ≤ -2 := hy
    funext g q1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have h1 := (dsum_bounds hw).2
    rw [B_const_low j (x := x + dsum col (j + 2) w) (y := y + dsum col (j + 2) w)
      (by omega) (by omega)]

/-- Above the range, the behaviour is constant. -/
theorem B_const_high : ∀ (j : ℕ) {x y : ℤ}, (n : ℤ) + 1 ≤ x + Dmin n col (j + 1) →
    (n : ℤ) + 1 ≤ y + Dmin n col (j + 1) → B n col (j + 1) x = B n col (j + 1) y
  | 0, x, y, hx, hy => by
    have key : ∀ z : ℤ, (n : ℤ) + 1 ≤ z + Dmin n col 1 → B n col 1 z = fun _ _ => cap 0 := by
      intro z hz
      have hz' : (n : ℤ) + 1 ≤ z + (0 + dmin n col 1) := hz
      funext g c1
      show cap _ = cap 0
      congr 1
      refine Finset.sum_eq_zero (fun w hw => Finset.sum_eq_zero (fun c _ => ?_))
      have h1 := (dsum_bounds hw).1
      have h2 := (carry_range (n := n) c c1).2
      exact if_neg (by omega)
    rw [key x hx, key y hy]
  | j + 1, x, y, hx, hy => by
    have hx' : (n : ℤ) + 1 ≤ x + (Dmin n col (j + 1) + dmin n col (j + 2)) := hx
    have hy' : (n : ℤ) + 1 ≤ y + (Dmin n col (j + 1) + dmin n col (j + 2)) := hy
    funext g q1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have h1 := (dsum_bounds hw).1
    rw [B_const_high j (x := x + dsum col (j + 2) w) (y := y + dsum col (j + 2) w)
      (by omega) (by omega)]

/-- The number of levels in `1..j` at which cell `c` is a blank. -/
def cc (col : Col) (c : Fin 3) : ℕ → ℕ
  | 0 => 0
  | j + 1 => cc col c j + (if col c = .blank (j + 1) then 1 else 0)

/-- A cell is a blank of at most one level. -/
theorem cc_le_one (c : Fin 3) (j : ℕ) : cc col c j ≤ 1 := by
  cases h : col c with
  | dig d =>
    have e : ∀ j, cc col c j = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp [cc, ih, h]
    rw [e]; omega
  | blank L =>
    have e : ∀ j, cc col c j = if 1 ≤ L ∧ L ≤ j then 1 else 0 := by
      intro j
      induction j with
      | zero => show 0 = _; split_ifs <;> omega
      | succ j ih =>
        show cc col c j + (if col c = .blank (j + 1) then 1 else 0) = _
        rw [ih, h]
        simp only [Cell.blank.injEq]
        split_ifs <;> omega
    rw [e]; split_ifs <;> omega

theorem Dmax_eq : ∀ j : ℕ, Dmax n col j = ((n : ℤ) - 1) * ((cc col 0 j + cc col 1 j : ℕ) : ℤ)
  | 0 => by simp [Dmax, cc]
  | j + 1 => by
    rw [Dmax_succ, Dmax_eq j, dmax, ← Int.mul_add]
    congr 1
    simp only [cc, rp]
    push_cast
    split_ifs <;> omega

theorem Dmin_eq : ∀ j : ℕ, Dmin n col j = -(((n : ℤ) - 1) * (cc col 2 j : ℤ))
  | 0 => by simp [Dmin, cc]
  | j + 1 => by
    rw [Dmin_succ, Dmin_eq j, dmin, ← Int.neg_add, ← Int.mul_add]
    rfl

/-- Two addend cells: `Dmax_j ≤ 2(n-1)`. -/
theorem Dmax_le (hn : 1 ≤ n) (j : ℕ) : Dmax n col j ≤ 2 * ((n : ℤ) - 1) := by
  rw [Dmax_eq]
  have h0 := cc_le_one (col := col) 0 j
  have h1 := cc_le_one (col := col) 1 j
  have : ((n : ℤ) - 1) * ((cc col 0 j + cc col 1 j : ℕ) : ℤ) ≤ ((n : ℤ) - 1) * 2 :=
    Int.mul_le_mul_of_nonneg_left (by push_cast; omega) (by omega)
  omega

/-- One sum cell: `Dmin_j ≥ -(n-1)`. -/
theorem Dmin_ge (hn : 1 ≤ n) (j : ℕ) : -((n : ℤ) - 1) ≤ Dmin n col j := by
  rw [Dmin_eq]
  have h2 := cc_le_one (col := col) 2 j
  have : ((n : ℤ) - 1) * (cc col 2 j : ℤ) ≤ ((n : ℤ) - 1) * 1 :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- **Size of the numbers**: the behaviour is constant on `x ≤ -2n`. -/
theorem B_low (hn : 1 ≤ n) (j : ℕ) {x : ℤ} (hx : x ≤ -2 * n) :
    B n col (j + 1) x = B n col (j + 1) (-2 * n) := by
  have := Dmax_le (col := col) hn (j + 1)
  exact B_const_low j (by omega) (by omega)

/-- **Size of the numbers**: the behaviour is constant on `x ≥ 2n`. -/
theorem B_high (hn : 1 ≤ n) (j : ℕ) {x : ℤ} (hx : 2 * n ≤ x) :
    B n col (j + 1) x = B n col (j + 1) (2 * n) := by
  have := Dmin_ge (col := col) hn (j + 1)
  exact B_const_high j (by omega) (by omega)

/-- The behaviour changes value only at integers in `(-2n, 2n]`. -/
theorem change_window (hn : 1 ≤ n) (j : ℕ) {x : ℤ}
    (h : B n col (j + 1) x ≠ B n col (j + 1) (x - 1)) : -2 * (n : ℤ) < x ∧ x ≤ 2 * n := by
  constructor
  · by_contra hc
    exact h (by rw [B_low hn j (x := x) (by omega), B_low hn j (x := x - 1) (by omega)])
  · by_contra hc
    exact h (by rw [B_high hn j (x := x) (by omega), B_high hn j (x := x - 1) (by omega)])

/-- **Lemma 6 with the size of the numbers**: at most 384 change points, all in `(-2n, 2n]`. -/
theorem lemma6_window (hn : 2 ≤ n) (j : ℕ) :
    ∃ S : Finset ℤ, S.card ≤ 384 ∧ (∀ s ∈ S, -2 * (n : ℤ) < s ∧ s ≤ 2 * n) ∧
      ∀ x, x ∉ S → B n col (j + 1) x = B n col (j + 1) (x - 1) := by
  obtain ⟨S, hS, hc⟩ := lemma6 (col := col) hn j
  refine ⟨S.filter (fun s => -2 * (n : ℤ) < s ∧ s ≤ 2 * n), le_trans (card_filter_le _ _) hS,
    fun s hs => (mem_filter.1 hs).2, fun x hx => ?_⟩
  by_cases h : x ∈ S
  · by_contra hne
    exact hx (mem_filter.2 ⟨h, change_window (by omega) j hne⟩)
  · exact hc x h

end Size

section Algorithm

variable {n : ℕ}

theorem upd_zero_of_mem {col : Col} {j : ℕ} {w : Vec} (hw : w ∈ loc n col j) :
    upd col j 0 w = w := by
  funext c
  unfold upd
  split_ifs with h
  · rfl
  · exact ((mem_loc.1 hw c).2 h).symm

/-- For a local filling `w` at level `j + 2`: `x(w) = x_i + d(w)`. -/
theorem xsum_of_mem {col : Col} {j : ℕ} {w : Vec} (hw : w ∈ loc n col (j + 2)) :
    xsum col (j + 1) w = xsum col (j + 2) 0 + dsum col (j + 2) w := by
  have e : xsum col (j + 1) (upd col (j + 2) 0 w) = xsum col (j + 2) 0 + dsum col (j + 2) w :=
    xsum_upd col (j + 1) 0 w
  rw [upd_zero_of_mem hw] at e
  exact e

/-- **Corollary of Lemma 4** (with fact (i) of Lemma 5): the states after a column are the
images under the behaviour at the integers of the window `x_i + [dmin, dmax]`. -/
theorem image_step_eq (hn : 1 ≤ n) (j : ℕ) (col : Col) (g : Q (j + 1)) :
    (loc n col (j + 2)).image (step n (j + 1) g col) =
      (Icc (xsum col (j + 2) 0 + dmin n col (j + 2))
        (xsum col (j + 2) 0 + dmax n col (j + 2))).image (fun y => B n col (j + 1) y g) := by
  ext g'
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hb := dsum_bounds hw
    exact ⟨xsum col (j + 2) 0 + dsum col (j + 2) w, ⟨by omega, by omega⟩,
      by rw [step_eq_B, xsum_of_mem hw]⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    obtain ⟨w, hw, e⟩ := exists_dsum (n := n) (col := col) (j := j + 2)
      (t := y - xsum col (j + 2) 0) hn (by omega) (by omega)
    refine ⟨w, hw, ?_⟩
    rw [step_eq_B, xsum_of_mem hw, e, show xsum col (j + 2) 0 + (y - xsum col (j + 2) 0) = y by
      omega]

/-- One integer per piece of `[lo, hi]`: `lo` and the change points in `(lo, hi]`. -/
def reps (S : Finset ℤ) (lo hi : ℤ) : Finset ℤ := insert lo (S.filter (fun s => lo < s ∧ s ≤ hi))

theorem reps_sub {S : Finset ℤ} {lo hi : ℤ} (h : lo ≤ hi) : reps S lo hi ⊆ Icc lo hi := by
  intro p hp
  rw [reps, mem_insert, mem_filter] at hp
  rw [mem_Icc]
  rcases hp with rfl | ⟨_, h1, h2⟩
  · exact ⟨le_rfl, h⟩
  · exact ⟨le_of_lt h1, h2⟩

/-- Every integer of `[lo, hi]` has a representative at or before it, with the function
constant in between. -/
theorem exists_rep {β : Type*} {F : ℤ → β} {S : Finset ℤ} (hF : ChangesIn F S) (lo hi : ℤ) :
    ∀ k : ℕ, ∀ y, y = lo + k → y ≤ hi →
      ∃ p ∈ reps S lo hi, p ≤ y ∧ ∀ z, p ≤ z → z ≤ y → F z = F y
  | 0, y, hy, _ => ⟨lo, mem_insert_self _ _, by omega, fun z h1 h2 => by
      rw [show z = y by omega]⟩
  | k + 1, y, hy, hyh => by
    by_cases hs : y ∈ S
    · exact ⟨y, mem_insert_of_mem (mem_filter.2 ⟨hs, by omega, hyh⟩), le_rfl,
        fun z h1 h2 => by rw [show z = y by omega]⟩
    · obtain ⟨p, hp, hpy, hc⟩ := exists_rep hF lo hi k (y - 1) (by omega) (by omega)
      refine ⟨p, hp, by omega, fun z h1 h2 => ?_⟩
      rcases lt_or_eq_of_le h2 with h | h
      · rw [hc z h1 (by omega), hF y hs]
      · rw [h]

/-- On an interval, a function takes the values it takes at the representatives. -/
theorem image_Icc_eq {β : Type*} [DecidableEq β] {F : ℤ → β} {S : Finset ℤ} (hF : ChangesIn F S)
    {lo hi : ℤ} (h : lo ≤ hi) : (Icc lo hi).image F = (reps S lo hi).image F := by
  ext b
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_Icc] at hy
    obtain ⟨p, hp, hpy, hc⟩ := exists_rep hF lo hi (y - lo).toNat y (by omega) hy.2
    exact ⟨p, hp, hc p le_rfl hpy⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, reps_sub h hp, rfl⟩

theorem changesIn_apply {α β : Type*} {F : ℤ → α → β} {S : Finset ℤ} (h : ChangesIn F S)
    (a : α) : ChangesIn (fun x => F x a) S := fun x hx => by
  show F x a = F (x - 1) a
  rw [h x hx]

/-- The window `x_i + [dmin, dmax]` of a column for the level-`(j + 2)` blanks. -/
def winLo (n : ℕ) (col : Col) (j : ℕ) : ℤ := xsum col (j + 2) 0 + dmin n col (j + 2)

def winHi (n : ℕ) (col : Col) (j : ℕ) : ℤ := xsum col (j + 2) 0 + dmax n col (j + 2)

/-- Section 5.5, steps 2 and 3: the reachable states of the level-`(j + 1)` machine, through the
behaviours at one integer per piece of each window. -/
def reachB (n j : ℕ) : Finset (Q (j + 1)) → List Col → Finset (Q (j + 1))
  | R, [] => R
  | R, col :: cols => reachB n j (R.biUnion (fun g =>
      (reps (Sset n col (j + 1)) (winLo n col j) (winHi n col j)).image
        (fun y => B n col (j + 1) y g))) cols

theorem reachB_eq (hn : 2 ≤ n) (j : ℕ) : ∀ (cols : List Col) (R : Finset (Q (j + 1))),
    reachB n j R cols = reach n (j + 1) R cols
  | [], _ => rfl
  | col :: cols, R => by
    rw [reachB, reachB_eq hn j cols]
    show reach n (j + 1) _ cols = reach n (j + 1)
      (R.biUnion (fun g => (loc n col (j + 2)).image (step n (j + 1) g col))) cols
    congr 1
    refine Finset.biUnion_congr rfl (fun g _ => ?_)
    rw [image_step_eq (by omega)]
    exact (image_Icc_eq (changesIn_apply (B_changes hn j) g)
      (by have := dmin_le_dmax (n := n) (col := col) (j := j + 2) (by omega)
          unfold winLo winHi; omega)).symm

theorem step_one_eq {col : Col} (g : Q 1) (u : Vec) :
    step n 1 g col u = B n col 1 (xsum col 1 u) g :=
  step_eq_B 0 g u

/-- Level 1 through the behaviours: `run_1(., i) = T_1(β_1(x_i))(run_1(., i - 1))`. -/
def runB (n : ℕ) : Q 1 → List Col → Q 1
  | g, [] => g
  | g, col :: cols => runB n (B n col 1 (xsum col 1 0) g) cols

theorem runB_eq : ∀ (cols : List Col) (g : Q 1),
    runB n g cols = run n 1 g cols (cols.map (fun _ => 0))
  | [], _ => rfl
  | col :: cols, g => by
    rw [runB, runB_eq cols, List.map_cons, run, step_one_eq]

/-- The algorithm of Section 5.5, with the behaviours as the primitive: no filling of a column
is enumerated, only one integer per piece of each window. -/
def decideB (n : ℕ) : ℕ → List Col → Bool
  | 0, _ => false
  | 1, cols => decide (runB n (init 1) cols (init 0) ≠ 0)
  | j + 2, cols => decide (∃ g ∈ reachB n j {init (j + 1)} cols, acc (j + 1) g = true)

theorem decideB_eq (hn : 2 ≤ n) : ∀ (k : ℕ) (cols : List Col),
    decideB n k cols = decideLevel n k cols
  | 0, _ => rfl
  | 1, cols => by
    show decide (runB n (init 1) cols (init 0) ≠ 0) =
      decide (run n 1 (init 1) cols (cols.map (fun _ => 0)) (init 0) ≠ 0)
    rw [runB_eq]
  | j + 2, cols => by
    show decide (∃ g ∈ reachB n j {init (j + 1)} cols, acc (j + 1) g = true) =
      decide (∃ g ∈ reach n (j + 1) {init (j + 1)} cols, acc (j + 1) g = true)
    rw [reachB_eq hn]

/-- **Section 5.5, correctness**: the procedure through the behaviours answers the level-`k`
question. -/
theorem decideB_iff (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (t : Cell)
    (hd : DigOK n cols) (ht : ∀ d, t = .dig d → d < n) :
    decideB n k (cols ++ [boundary t]) = true ↔ Puzzle n k cols t := by
  rw [decideB_eq hn]
  exact puzzle_iff hn k hk cols t hd ht

end Algorithm

section DigitFree

variable {n : ℕ} {col : Col} {j : ℕ}

/-- `cap(f(t))`: the capped number of local fillings at level `j` with signed sum `t`, by
facts (i) to (iv) of Lemma 5. -/
def capf (n : ℕ) (col : Col) (j : ℕ) (t : ℤ) : ℕ :=
  if t < dmin n col j ∨ dmax n col j < t then 0
  else if t = dmin n col j ∨ t = dmax n col j then 1
  else if 2 ≤ rp col j + rm col j then 2 else 1

theorem capf_eq (hn : 2 ≤ n) (t : ℤ) :
    min 2 ((loc n col j).filter (fun w => dsum col j w = t)).card = capf n col j t := by
  have e : (loc n col j).filter (fun w => dsum col j w = t) =
      (loc n col j).filter (fun w => t ≤ 0 + dsum col j w ∧ 0 + dsum col j w ≤ t) :=
    Finset.filter_congr (fun w _ => by constructor <;> intro h <;> omega)
  rw [e]
  have h5 := lemma5 (n := n) (col := col) (j := j) hn (le_refl t) 0
  unfold hits at h5
  rw [h5]
  unfold capf
  split_ifs <;> omega

/-- The representatives of `[lo, hi]`, none if it is empty. -/
def repsF (S : Finset ℤ) (lo hi : ℤ) : Finset ℤ := (reps S lo hi).filter (fun p => p ≤ hi)

/-- The representatives and the integers just after them: enough to see two different
integers with the same value. -/
def reps2 (S : Finset ℤ) (lo hi : ℤ) : Finset ℤ :=
  repsF S lo hi ∪ ((repsF S lo hi).image (· + 1)).filter (fun p => p ≤ hi)

theorem mem_reps_ge {S : Finset ℤ} {lo hi p : ℤ} (h : p ∈ reps S lo hi) : lo ≤ p := by
  rw [reps, mem_insert, mem_filter] at h
  rcases h with rfl | ⟨_, h1, _⟩
  · exact le_rfl
  · exact le_of_lt h1

theorem repsF_bounds {S : Finset ℤ} {lo hi p : ℤ} (h : p ∈ repsF S lo hi) : lo ≤ p ∧ p ≤ hi := by
  rw [repsF, mem_filter] at h
  exact ⟨mem_reps_ge h.1, h.2⟩

theorem reps2_bounds {S : Finset ℤ} {lo hi p : ℤ} (h : p ∈ reps2 S lo hi) : lo ≤ p ∧ p ≤ hi := by
  rw [reps2, mem_union, mem_filter, mem_image] at h
  rcases h with h | ⟨⟨q, hq, rfl⟩, h2⟩
  · exact repsF_bounds h
  · have := repsF_bounds hq
    exact ⟨by omega, h2⟩

/-- A value is taken on `[lo, hi]` iff it is taken at a representative. -/
theorem exists_iff_repsF {β : Type*} {F : ℤ → β} {S : Finset ℤ} (hF : ChangesIn F S)
    (lo hi : ℤ) (b : β) :
    (∃ y, lo ≤ y ∧ y ≤ hi ∧ F y = b) ↔ ∃ p ∈ repsF S lo hi, F p = b := by
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    obtain ⟨p, hp, hpy, hc⟩ := exists_rep hF lo hi (y - lo).toNat y (by omega) h2
    exact ⟨p, mem_filter.2 ⟨hp, by omega⟩, by rw [hc p le_rfl hpy, h3]⟩
  · rintro ⟨p, hp, h⟩
    have := repsF_bounds hp
    exact ⟨p, this.1, this.2, h⟩

/-- A value is taken at two integers of `[lo, hi]` iff it is taken at two points of `reps2`. -/
theorem exists2_iff_reps2 {β : Type*} {F : ℤ → β} {S : Finset ℤ} (hF : ChangesIn F S)
    (lo hi : ℤ) (b : β) :
    (∃ y y', lo ≤ y ∧ y < y' ∧ y' ≤ hi ∧ F y = b ∧ F y' = b) ↔
      ∃ p ∈ reps2 S lo hi, ∃ p' ∈ reps2 S lo hi, p < p' ∧ F p = b ∧ F p' = b := by
  constructor
  · rintro ⟨y, y', h1, h2, h3, h4, h5⟩
    obtain ⟨p', hp', hpy', hc'⟩ := exists_rep hF lo hi (y' - lo).toNat y' (by omega) h3
    have hp'F : p' ∈ repsF S lo hi := mem_filter.2 ⟨hp', by omega⟩
    by_cases hle : p' ≤ y
    · refine ⟨p', mem_union_left _ hp'F, p' + 1,
        mem_union_right _ (mem_filter.2 ⟨mem_image.2 ⟨p', hp'F, rfl⟩, by omega⟩), by omega, ?_, ?_⟩
      · rw [hc' p' le_rfl hpy', h5]
      · rw [hc' (p' + 1) (by omega) (by omega), h5]
    · obtain ⟨p, hp, hpy, hc⟩ := exists_rep hF lo hi (y - lo).toNat y (by omega) (by omega)
      refine ⟨p, mem_union_left _ (mem_filter.2 ⟨hp, by omega⟩), p', mem_union_left _ hp'F,
        by omega, ?_, ?_⟩
      · rw [hc p le_rfl hpy, h4]
      · rw [hc' p' le_rfl hpy', h5]
  · rintro ⟨p, hp, p', hp', h1, h2, h3⟩
    have a := reps2_bounds hp
    have a' := reps2_bounds hp'
    exact ⟨p, p', a.1, h1, a'.2, h2, h3⟩

/-- Lemma 5 for the pieces of `F`: the capped number of local fillings `w` at level `j` with
`F (x + d(w)) = b`, read off the values of `F` at finitely many integers. -/
def cntDF {β : Type*} [DecidableEq β] (n : ℕ) (col : Col) (j : ℕ) (F : ℤ → β) (S : Finset ℤ)
    (x : ℤ) (b : β) : ℕ :=
  if (∃ p ∈ reps2 S (x + dmin n col j) (x + dmax n col j),
        ∃ p' ∈ reps2 S (x + dmin n col j) (x + dmax n col j), p < p' ∧ F p = b ∧ F p' = b) ∨
      (2 ≤ rp col j + rm col j ∧
        ∃ p ∈ repsF S (x + dmin n col j + 1) (x + dmax n col j - 1), F p = b) then 2
  else if ∃ p ∈ repsF S (x + dmin n col j) (x + dmax n col j), F p = b then 1 else 0

theorem cntDF_eq {β : Type*} [DecidableEq β] (hn : 2 ≤ n) {F : ℤ → β} {S : Finset ℤ}
    (hF : ChangesIn F S) (x : ℤ) (b : β) :
    cntDF n col j F S x b = min 2 ((loc n col j).filter (fun w => F (x + dsum col j w) = b)).card := by
  have hP := pair_iff (n := n) (col := col) (j := j) hn F x b
  have hN := nonempty_iff (n := n) (col := col) (j := j) (by omega) F x b
  have e1 : (∃ t, dmin n col j ≤ t ∧ t ≤ dmax n col j ∧ F (x + t) = b) ↔
      ∃ p ∈ repsF S (x + dmin n col j) (x + dmax n col j), F p = b := by
    rw [← exists_iff_repsF hF]
    constructor
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨x + t, by omega, by omega, h3⟩
    · rintro ⟨y, h1, h2, h3⟩
      exact ⟨y - x, by omega, by omega, by rw [show x + (y - x) = y by omega]; exact h3⟩
  have e2 : (∃ t t', dmin n col j ≤ t ∧ t < t' ∧ t' ≤ dmax n col j ∧ F (x + t) = b ∧
      F (x + t') = b) ↔
      ∃ p ∈ reps2 S (x + dmin n col j) (x + dmax n col j),
        ∃ p' ∈ reps2 S (x + dmin n col j) (x + dmax n col j), p < p' ∧ F p = b ∧ F p' = b := by
    rw [← exists2_iff_reps2 hF]
    constructor
    · rintro ⟨t, t', h1, h2, h3, h4, h5⟩
      exact ⟨x + t, x + t', by omega, by omega, by omega, h4, h5⟩
    · rintro ⟨y, y', h1, h2, h3, h4, h5⟩
      exact ⟨y - x, y' - x, by omega, by omega, by omega,
        by rw [show x + (y - x) = y by omega]; exact h4,
        by rw [show x + (y' - x) = y' by omega]; exact h5⟩
  have e3 : (∃ t, dmin n col j < t ∧ t < dmax n col j ∧ F (x + t) = b) ↔
      ∃ p ∈ repsF S (x + dmin n col j + 1) (x + dmax n col j - 1), F p = b := by
    rw [← exists_iff_repsF hF]
    constructor
    · rintro ⟨t, h1, h2, h3⟩; exact ⟨x + t, by omega, by omega, h3⟩
    · rintro ⟨y, h1, h2, h3⟩
      exact ⟨y - x, by omega, by omega, by rw [show x + (y - x) = y by omega]; exact h3⟩
  rw [e1] at hN
  rw [e2, e3] at hP
  have c1 := Finset.one_lt_card (s := (loc n col j).filter (fun w => F (x + dsum col j w) = b))
  have c0 := Finset.card_pos (s := (loc n col j).filter (fun w => F (x + dsum col j w) = b))
  unfold cntDF
  split_ifs with h1 h2
  · have := c1.2 (hP.2 h1); omega
  · have := c0.2 (hN.2 h2)
    have : ¬ 1 < ((loc n col j).filter (fun w => F (x + dsum col j w) = b)).card :=
      fun h => h1 (hP.1 (c1.1 h))
    omega
  · have : ¬ 0 < ((loc n col j).filter (fun w => F (x + dsum col j w) = b)).card :=
      fun h => h2 (hN.1 (c0.1 h))
    omega

theorem cntDF_eq_zero {β : Type*} [DecidableEq β] {F : ℤ → β} {S : Finset ℤ} {x : ℤ} {b : β}
    (h : b ∉ (reps2 S (x + dmin n col j) (x + dmax n col j) ∪
      repsF S (x + dmin n col j + 1) (x + dmax n col j - 1)).image F) :
    cntDF n col j F S x b = 0 := by
  have h' : ∀ p ∈ reps2 S (x + dmin n col j) (x + dmax n col j) ∪
      repsF S (x + dmin n col j + 1) (x + dmax n col j - 1), F p ≠ b :=
    fun p hp hpb => h (mem_image.2 ⟨p, hp, hpb⟩)
  unfold cntDF
  split_ifs with h1 h2
  · exfalso
    rcases h1 with ⟨p, hp, -, -, -, hpb, -⟩ | ⟨-, p, hp, hpb⟩
    · exact h' p (mem_union_left _ hp) hpb
    · exact h' p (mem_union_right _ hp) hpb
  · exfalso
    obtain ⟨p, hp, hpb⟩ := h2
    exact h' p (mem_union_left _ (mem_union_left _ hp)) hpb
  · rfl

/-- The behaviour at level `j + 2` and integer `x`, computed from the behaviour `F` at level
`j + 1` at finitely many integers (`F` changes only in `S`): no filling is enumerated. -/
def Bnext (n : ℕ) (col : Col) (j : ℕ) (F : ℤ → Q (j + 1) → Q (j + 1)) (S : Finset ℤ) (x : ℤ) :
    Q (j + 2) → Q (j + 2) := fun g q1 =>
  cap (∑ b ∈ (reps2 S (x + dmin n col (j + 2)) (x + dmax n col (j + 2)) ∪
      repsF S (x + dmin n col (j + 2) + 1) (x + dmax n col (j + 2) - 1)).image F,
    cntDF n col (j + 2) F S x b * ∑ q0 : Q (j + 1), if b q0 = q1 then (g q0).val else 0)

theorem Bnext_eq (hn : 2 ≤ n) {S : Finset ℤ} (hF : ChangesIn (B n col (j + 1)) S) (x : ℤ) :
    Bnext n col j (B n col (j + 1)) S x = B n col (j + 2) x := by
  funext g q1
  apply Fin.ext
  let h : (Q (j + 1) → Q (j + 1)) → ℕ := fun b =>
    ∑ q0 : Q (j + 1), if b q0 = q1 then (g q0).val else 0
  have lhs : (Bnext n col j (B n col (j + 1)) S x g q1).val =
      min 2 (∑ b ∈ (reps2 S (x + dmin n col (j + 2)) (x + dmax n col (j + 2)) ∪
        repsF S (x + dmin n col (j + 2) + 1) (x + dmax n col (j + 2) - 1)).image (B n col (j + 1)),
        cntDF n col (j + 2) (B n col (j + 1)) S x b * h b) := rfl
  have rhs : (B n col (j + 2) x g q1).val =
      min 2 (∑ w ∈ loc n col (j + 2), h (B n col (j + 1) (x + dsum col (j + 2) w))) := rfl
  rw [lhs, rhs, sum_by_value (loc n col (j + 2)) (fun w => B n col (j + 1) (x + dsum col (j + 2) w)) h,
    ← cap_sum univ (fun b => ((loc n col (j + 2)).filter
      (fun w => B n col (j + 1) (x + dsum col (j + 2) w) = b)).card) h]
  congr 1
  refine (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => ?_)).trans
    (Finset.sum_congr rfl (fun b _ => ?_))
  · rw [cntDF_eq_zero hb, Nat.zero_mul]
  · rw [cntDF_eq hn hF]

/-- The behaviour at level 1, from the capped counts `cap(f(t))` of Lemma 5. -/
def B1df (n : ℕ) (col : Col) (x : ℤ) : Q 1 → Q 1 := fun g c1 =>
  cap (∑ c : Q 0, capf n col 1 ((n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) - x)
    * (g c).val)

theorem B1df_eq (hn : 2 ≤ n) (x : ℤ) : B1df n col x = B n col 1 x := by
  funext g c1
  apply Fin.ext
  show min 2 _ = min 2 (∑ w ∈ loc n col 1, ∑ c : Q 0,
      if x + dsum col 1 w = (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ)
      then (g c).val else 0)
  rw [Finset.sum_comm]
  have e : ∀ c : Q 0, (∑ w ∈ loc n col 1,
      if x + dsum col 1 w = (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ)
      then (g c).val else 0) =
      ((loc n col 1).filter (fun w => dsum col 1 w =
        (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) - x)).card * (g c).val := by
    intro c
    have hf : (loc n col 1).filter (fun w => x + dsum col 1 w =
        (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ)) =
        (loc n col 1).filter (fun w => dsum col 1 w =
          (n : ℤ) * (Fin.val (n := 2) c1 : ℤ) - (Fin.val (n := 2) c : ℤ) - x) :=
      Finset.filter_congr (fun w _ => by constructor <;> intro h <;> omega)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hf]
  simp only [e]
  conv_rhs => rw [← cap_sum]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [capf_eq hn]

/-- **The behaviours without trying digits**: level 1 from Lemma 5's counts, each next level
from the previous one at the representatives of its pieces. -/
def Bdf (n : ℕ) (col : Col) : (j : ℕ) → ℤ → Q (j + 1) → Q (j + 1)
  | 0 => B1df n col
  | j + 1 => Bnext n col j (Bdf n col j) (Sset n col (j + 1))

theorem Bdf_eq (hn : 2 ≤ n) : ∀ j : ℕ, Bdf n col j = B n col (j + 1)
  | 0 => funext (B1df_eq hn)
  | j + 1 => by
    funext x
    show Bnext n col j (Bdf n col j) (Sset n col (j + 1)) x = B n col (j + 2) x
    rw [Bdf_eq hn j]
    exact Bnext_eq hn (B_changes hn j) x

/-- Section 5.5 with `Bdf`: the reachable states. -/
def reachDF (n j : ℕ) : Finset (Q (j + 1)) → List Col → Finset (Q (j + 1))
  | R, [] => R
  | R, col :: cols => reachDF n j (R.biUnion (fun g =>
      (reps (Sset n col (j + 1)) (winLo n col j) (winHi n col j)).image
        (fun y => Bdf n col j y g))) cols

theorem reachDF_eq (hn : 2 ≤ n) (j : ℕ) : ∀ (cols : List Col) (R : Finset (Q (j + 1))),
    reachDF n j R cols = reachB n j R cols
  | [], _ => rfl
  | col :: cols, R => by
    rw [reachDF, reachB, reachDF_eq hn j cols, Bdf_eq hn j]

/-- Level 1 with `Bdf`. -/
def runDF (n : ℕ) : Q 1 → List Col → Q 1
  | g, [] => g
  | g, col :: cols => runDF n (Bdf n col 0 (xsum col 1 0) g) cols

theorem runDF_eq (hn : 2 ≤ n) : ∀ (cols : List Col) (g : Q 1), runDF n g cols = runB n g cols
  | [], _ => rfl
  | col :: cols, g => by
    rw [runDF, runB, runDF_eq hn cols, Bdf_eq hn 0]

/-- **The algorithm of Section 5.5**: it never enumerates the fillings of a column; it reads
each column's written digits, evaluates the behaviours at one integer per piece, and works with
the integers `x_i`, `dmin`, `dmax` and the change points. -/
def decideDF (n : ℕ) : ℕ → List Col → Bool
  | 0, _ => false
  | 1, cols => decide (runDF n (init 1) cols (init 0) ≠ 0)
  | j + 2, cols => decide (∃ g ∈ reachDF n j {init (j + 1)} cols, acc (j + 1) g = true)

theorem decideDF_eq (hn : 2 ≤ n) : ∀ (k : ℕ) (cols : List Col),
    decideDF n k cols = decideB n k cols
  | 0, _ => rfl
  | 1, cols => by
    show decide (runDF n (init 1) cols (init 0) ≠ 0) = decide (runB n (init 1) cols (init 0) ≠ 0)
    rw [runDF_eq hn]
  | j + 2, cols => by
    show decide (∃ g ∈ reachDF n j {init (j + 1)} cols, acc (j + 1) g = true) =
      decide (∃ g ∈ reachB n j {init (j + 1)} cols, acc (j + 1) g = true)
    rw [reachDF_eq hn]

/-- **Theorem A, correctness**: the algorithm of Section 5.5 answers the level-`k` question. -/
theorem decideDF_iff (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (t : Cell)
    (hd : DigOK n cols) (ht : ∀ d, t = .dig d → d < n) :
    decideDF n k (cols ++ [boundary t]) = true ↔ Puzzle n k cols t := by
  rw [decideDF_eq hn]
  exact decideB_iff hn k hk cols t hd ht

end DigitFree

/-! ## Examples in base `10^18`

Trying digits is hopeless here (a column has up to `10^54` fillings); the kernel runs
`decideDF`, whose answers are the truth by `decideDF_iff`. -/

/-- The answer of the Section 5.5 algorithm is the truth (a form of `decideDF_iff` for
examples). -/
theorem puzzle_iff_DF {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {cols : List Col} {t : ℕ}
    (ht : t < n) (hd : digCheck n cols = true) :
    Puzzle n k cols (.dig t) ↔ decideDF n k (cols ++ [boundary (.dig t)]) = true :=
  (decideDF_iff hn k hk cols (.dig t) (digOK_of_check hd) (fun d hd => by cases hd; exact ht)).symm

/-- `1C + 1B = 2_` (`C` of level 3, `B` of level 2, the last digit of the sum of level 1):
the level-3 answer is "yes" (take `C = n - 1`: then only `B = 0` leaves a sum digit). -/
def ex6 : List Col := [![.blank 3, .blank 2, .blank 1], ![.dig 1, .dig 1, .dig 2]]

/-- `_C + _B = 1_` with the cells as in `ex6`, the first addend's leading digit of level 1:
the level-3 answer is "no" (every `B` leaves exactly one filling). -/
def ex7 : List Col := [![.blank 3, .blank 2, .blank 1], ![.blank 1, .dig 0, .dig 1]]

set_option maxRecDepth 100000 in
/-- `1A_ + 10_ = 250` in base `10^18`: "yes" at level 2 (as in base 10, `section6_ex4`). -/
theorem bigBase_ex4 : Puzzle (10 ^ 18) 2 ex4 (.dig 0) := by
  rw [puzzle_iff_DF (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
/-- `10A + 10_ = 2__` in base `10^18`: "no" at level 2 (as in base 10, `section6_ex2`). -/
theorem bigBase_ex2 : ¬ Puzzle (10 ^ 18) 2 ex2 (.dig 0) := by
  rw [puzzle_iff_DF (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)]
  decide +kernel

set_option maxRecDepth 100000 in
/-- Level 3 in base `10^18`: `ex6` is a "yes" instance and `ex7` a "no" instance. -/
theorem bigBase_level3 : Puzzle (10 ^ 18) 3 ex6 (.dig 0) ∧ ¬ Puzzle (10 ^ 18) 3 ex7 (.dig 0) := by
  rw [puzzle_iff_DF (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel),
    puzzle_iff_DF (by decide +kernel) (by omega) (by decide +kernel) (by decide +kernel)]
  decide +kernel

end Bookworm
