import TilesProof.BookwormSubtraction

/-!
# The counting behind the running time of Theorem A0 (Section 4.4 of `bookworm_in_p.md`)

Lean has no notion of running time, so the bound `O(C_k n^3 m)` itself is not proved here. The
note's running-time paragraph evaluates the step functions with a table and counts the table
operations; the facts it counts with are proved:

* `step_local`, `step_restr`: `step_j(g, i, u)` depends on `u` only at the blanks of levels
  above `j` (in columns without blanks of level 0), so a table with one entry per state and per
  filling of those blanks (`aboveFills`, `restr_mem`) gives every value that is needed;
* `card_aboveFills`: there are `n^na` such fillings, `na` the number of cells above level `j`
  (`card_table`), and one entry is a sum over the `n^nb` local fillings of level `j`
  (`card_loc`) and the `|Q_{j-1}|` states;
* `na_add_nb`: a column has 3 cells, so `na + nb ≤ 3`; `card_Q_mono`: `|Q_j|` grows with `j`;
* `work_le`: so the table operations of one column, over the levels `1..k-1` plus one lookup per
  element of `R_i` and per local filling of the level-`k` blanks, number at most
  `k * |Q_{k-1}| * |Q_{k-2}| * n^3`, the note's bound (`C_k` adds a factor `|Q_{k-2}|` for the
  size of the objects); `C_two`, `C_three`: the note's values of `C_2` and `C_3`.
-/

namespace Bookworm

open Finset

/-- The level of a blank (`0` for a written digit). -/
def lvl : Cell → ℕ
  | .blank l => l
  | .dig _ => 0

variable {n : ℕ} {col : Col}

/-! ## A step reads only the digits of the levels above -/

theorem upd_agree {j : ℕ} {u u' w : Vec} (hu : ∀ c, j + 1 < lvl (col c) → u c = u' c) :
    ∀ c, j < lvl (col c) → upd col (j + 1) u w c = upd col (j + 1) u' w c := by
  intro c hc
  unfold upd
  split_ifs with h
  · rfl
  · apply hu c
    cases hcol : col c with
    | dig d => rw [hcol] at hc; simp [lvl] at hc
    | blank l =>
      rw [hcol] at hc h
      simp only [lvl] at hc ⊢
      have : l ≠ j + 1 := fun e => h (by rw [e])
      omega

theorem digit_agree {x x' : Vec} (h0 : ∀ c, col c ≠ .blank 0)
    (h : ∀ c, 0 < lvl (col c) → x c = x' c) (c : Fin 3) : digit col x c = digit col x' c := by
  unfold digit
  cases hcol : col c with
  | dig d => rfl
  | blank l =>
    show x c = x' c
    apply h c
    have h1 := h0 c
    rw [hcol] at h1 ⊢
    simp only [lvl]
    have : l ≠ 0 := fun e => h1 (by rw [e])
    omega

theorem allows_agree {x x' : Vec} (h0 : ∀ c, col c ≠ .blank 0)
    (h : ∀ c, 0 < lvl (col c) → x c = x' c) (a b : ℕ) :
    allows n col x a b = allows n col x' a b := by
  unfold allows
  rw [digit_agree h0 h 0, digit_agree h0 h 1, digit_agree h0 h 2]

/-- `step_j(g, i, u)` depends on `u` only at the blanks of levels above `j`. -/
theorem step_local (h0 : ∀ c, col c ≠ .blank 0) : ∀ (j : ℕ) (g : Q j) (u u' : Vec),
    (∀ c, j < lvl (col c) → u c = u' c) → step n j g col u = step n j g col u'
  | 0, _, _, _, _ => rfl
  | 1, g, u, u', hu => by
    funext c1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun c _ => ?_))
    have hx : ∀ c', 0 < lvl (col c') → upd col 1 u w c' = upd col 1 u' w c' :=
      upd_agree (j := 0) hu
    have e := allows_agree (n := n) h0 hx (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
    by_cases ha : allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
    · rw [if_pos ha, if_pos (e ▸ ha)]
    · rw [if_neg ha, if_neg (e ▸ ha)]
  | j + 2, g, u, u', hu => by
    funext q1
    show cap _ = cap _
    congr 1
    refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun q0 _ => ?_))
    rw [step_local h0 (j + 1) q0 (upd col (j + 2) u w) (upd col (j + 2) u' w)
      (upd_agree (j := j + 1) hu)]

/-! ## The table of one step function -/

/-- The number of cells above level `j` (blanks of a higher level). -/
def na (col : Col) (j : ℕ) : ℕ := (univ.filter (fun c => j < lvl (col c))).card

/-- The fillings of the blanks above level `j` (`0` at the other cells). -/
def aboveFills (n : ℕ) (col : Col) (j : ℕ) : Finset Vec :=
  Fintype.piFinset (fun c => if j < lvl (col c) then range n else {0})

/-- `u` restricted to the blanks above level `j`. -/
def restr (col : Col) (j : ℕ) (u : Vec) : Vec := fun c => if j < lvl (col c) then u c else 0

theorem step_restr (h0 : ∀ c, col c ≠ .blank 0) (j : ℕ) (g : Q j) (u : Vec) :
    step n j g col u = step n j g col (restr col j u) :=
  step_local h0 j g u _ (fun c hc => by simp [restr, hc])

theorem restr_mem {j : ℕ} {u : Vec} (hu : ∀ c, j < lvl (col c) → u c < n) :
    restr col j u ∈ aboveFills n col j := by
  rw [aboveFills, Fintype.mem_piFinset]
  intro c
  by_cases h : j < lvl (col c)
  · simp [restr, h, hu c h]
  · simp [restr, h]

theorem card_aboveFills (col : Col) (j : ℕ) : (aboveFills n col j).card = n ^ na col j := by
  unfold aboveFills na
  rw [Fintype.card_piFinset]
  have e : ∀ c, (if j < lvl (col c) then range n else ({0} : Finset ℕ)).card =
      if j < lvl (col c) then n else 1 := by
    intro c; split_ifs <;> simp
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, Nat.mul_one]

/-- **The table**: every value `step_j(g, i, u)` with digits below `n` is one of the values at
the `|Q_j| * n^na` pairs of a state and a filling of the blanks above `j`. -/
theorem card_table (h0 : ∀ c, col c ≠ .blank 0) (j : ℕ) :
    ((univ : Finset (Q j)) ×ˢ aboveFills n col j).card = Fintype.card (Q j) * n ^ na col j ∧
    ∀ (g : Q j) (u : Vec), (∀ c, j < lvl (col c) → u c < n) →
      ∃ p ∈ (univ : Finset (Q j)) ×ˢ aboveFills n col j, step n j g col u = step n j p.1 col p.2 := by
  refine ⟨by rw [Finset.card_product, Finset.card_univ, card_aboveFills], fun g u hu => ?_⟩
  exact ⟨(g, restr col j u), Finset.mem_product.2 ⟨Finset.mem_univ _, restr_mem hu⟩,
    step_restr h0 j g u⟩

/-! ## Counting -/

/-- A column has 3 cells: those above level `j` and those of level `j` are at most 3. -/
theorem na_add_nb (col : Col) (j : ℕ) : na col j + nb col j ≤ 3 := by
  unfold na nb
  have hd : Disjoint (univ.filter (fun c => j < lvl (col c)))
      (univ.filter (fun c => col c = .blank j)) := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2
    rw [h2] at h1
    simp [lvl] at h1
  have h := Finset.card_union_add_card_inter (univ.filter (fun c => j < lvl (col c)))
    (univ.filter (fun c => col c = .blank j))
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.card_empty] at h
  have h3 := Finset.card_le_univ (univ.filter (fun c => j < lvl (col c)) ∪
    univ.filter (fun c => col c = .blank j))
  simp only [Fintype.card_fin] at h3
  omega

theorem card_Q_mono : ∀ {i i' : ℕ}, i ≤ i' → Fintype.card (Q i) ≤ Fintype.card (Q i')
  | i, 0, h => by rw [Nat.le_zero.1 h]
  | i, i' + 1, h => by
    rcases Nat.lt_or_ge i (i' + 1) with h' | h'
    · have := card_Q_mono (i := i) (i' := i') (by omega)
      rw [card_Q_succ]
      exact this.trans (Nat.lt_pow_self (by omega)).le
    · rw [show i = i' + 1 by omega]

theorem card_Q_pos (j : ℕ) : 0 < Fintype.card (Q j) :=
  lt_of_lt_of_le (by rw [card_Q_zero]; omega) (card_Q_mono (Nat.zero_le j))

/-- The table operations of one column for a level-`(k+1)` question: at each level `j = 1..k`
the table of `step_j` (`|Q_j| * n^na` entries, each a sum of `n^nb * |Q_{j-1}|` terms), then
one lookup per state of `R_i` and per local filling of the level-`(k+1)` blanks. -/
def work (n : ℕ) (col : Col) (k : ℕ) : ℕ :=
  (∑ j ∈ range k, Fintype.card (Q (j + 1)) * n ^ na col (j + 1) *
      (n ^ nb col (j + 1) * Fintype.card (Q j))) + Fintype.card (Q k) * n ^ nb col (k + 1)

/-- **The note's count**: the work of one column at level `k + 1` is at most
`(k+1) * |Q_k| * |Q_{k-1}| * n^3`. -/
theorem work_le (hn : 1 ≤ n) (col : Col) (k : ℕ) :
    work n col k ≤ (k + 1) * (Fintype.card (Q k) * n ^ 3 * Fintype.card (Q (k - 1))) := by
  set X := Fintype.card (Q k) * n ^ 3 * Fintype.card (Q (k - 1)) with hX
  have hterm : ∀ j ∈ range k, Fintype.card (Q (j + 1)) * n ^ na col (j + 1) *
      (n ^ nb col (j + 1) * Fintype.card (Q j)) ≤ X := by
    intro j hj
    have hjk := Finset.mem_range.1 hj
    have hp : n ^ na col (j + 1) * n ^ nb col (j + 1) ≤ n ^ 3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hn (na_add_nb col (j + 1))
    rw [← Nat.mul_assoc, Nat.mul_assoc (Fintype.card (Q (j + 1)))]
    exact Nat.mul_le_mul (Nat.mul_le_mul (card_Q_mono (by omega)) hp) (card_Q_mono (by omega))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range] at hsum
  have hlast : Fintype.card (Q k) * n ^ nb col (k + 1) ≤ X := by
    have hp : n ^ nb col (k + 1) ≤ n ^ 3 := by
      apply Nat.pow_le_pow_right hn
      have := na_add_nb col (k + 1)
      omega
    exact (Nat.mul_le_mul_left _ hp).trans (Nat.le_mul_of_pos_right _ (card_Q_pos _))
  unfold work
  rw [Nat.succ_mul]
  omega

/-- The note's constants `C_k = k * |Q_{k-1}| * |Q_{k-2}|^2` for `k = 2, 3`. -/
theorem C_two : 2 * Fintype.card (Q 1) * Fintype.card (Q 0) ^ 2 = 72 := by
  rw [card_Q_one, card_Q_zero]; decide

theorem C_three : 3 * Fintype.card (Q 2) * Fintype.card (Q 1) ^ 2 = 3 * 19683 * 81 := by
  rw [card_Q_succ, card_Q_one]; decide

end Bookworm
