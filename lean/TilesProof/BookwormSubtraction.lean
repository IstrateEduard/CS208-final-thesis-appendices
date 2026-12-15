import TilesProof.BookwormExamples

/-!
# Section 4.5 of `bookworm_in_p.md`: subtraction, and what validity means for the numbers

* What `Valid` means (`valid_iff_val`): with written digits of the sum row below `n`, carries as
  in `Valid` exist exactly when the numbers add up, `A + B + c = S`, where `A`, `B`, `S` are the
  numbers the three rows spell in base `n` (`val`). For an instance with top cell `t` the sum
  row is read with `t` as its leading digit (`puzzle_valid_iff_val`). This checks the
  column-by-column definition against the arithmetic it encodes.
* The encoding of fillings (`card_fills`): there are exactly `n ^ b` encoded fillings of the `b`
  blanks of level `j`, so "exactly one filling" in the definitions counts digit assignments.
* Subtraction (Section 4.5 of the note). A subtractive restoration is a written subtraction
  `x - y = z` with borrows: cells `0, 1, 2` of a column are `x_i, y_i, z_i`, the top cell `t`
  belongs to the minuend (boundary column `(t, 0, 0)`), and borrows `β_0 = 0, ..., β_{m+1} = 0`
  satisfy `x_i - y_i - β_{i-1} = z_i - n β_i` (`SubValid`). The level-`k` question is defined
  as for addition (`SubPuzzle`). Relabelling the rows `(x, y, z) ↦ (y, z, x)` (`rel`) gives the
  addition `y + z = x` with the same blanks: the borrows are the carries (`subValid_iff`). So the
  machines of Section 4 decide subtraction too (`subPuzzle_iff`). The numeric meaning of
  `SubValid` is `X - Y - b = Z` (`subValid_iff_val`).
-/

namespace Bookworm

open Finset

/-! ## Subtraction -/

/-- Subtractive validity: starting with borrow `b`, borrows exist with `x - y - b = z - n * b'`
in every column (cells `0, 1, 2` are `x, y, z`), the last one `0`. -/
def SubValid (n : ℕ) : ℕ → List Col → List Vec → Prop
  | b, [], [] => b = 0
  | b, col :: cols, x :: X => ∃ b' : ℕ,
      (digit col x 0 : ℤ) - digit col x 1 - b = digit col x 2 - n * b' ∧ SubValid n b' cols X
  | _, _, _ => False

/-- `∃! v_j ... ∃! v_1 : the subtraction is valid` (as `S` for addition). -/
def SubS (n : ℕ) (cols : List Col) : ℕ → List Vec → Prop
  | 0, X => SubValid n 0 cols X
  | j + 1, U => ∃! W, W ∈ fills n (j + 1) cols ∧ SubS n cols j (mergeL (j + 1) cols U W)

/-- The level-`k` question for the columns of a subtraction (boundary column included). -/
def SubLevel (n k : ℕ) (cols : List Col) : Prop := ∃ V ∈ fills n k cols, SubS n cols (k - 1) V

/-- The boundary column `(t, 0, 0)` of a subtraction: `t` is the top digit of the minuend. -/
def subBoundary (t : Cell) : Col := ![t, .dig 0, .dig 0]

/-- The level-`k` question for a subtraction with columns `cols` and top cell `t`. -/
def SubPuzzle (n k : ℕ) (cols : List Col) (t : Cell) : Prop :=
  SubLevel n k (cols ++ [subBoundary t])

/-- The row relabelling: cell `c` of the addition is cell `rot c` of the subtraction, so the
addition reads `y + z = x`. -/
def rot : Fin 3 → Fin 3 := ![1, 2, 0]

/-- The inverse relabelling. -/
def rotInv : Fin 3 → Fin 3 := ![2, 0, 1]

/-- A column of a subtraction, relabelled as a column of an addition. -/
def rel (col : Col) : Col := fun c => col (rot c)

/-- Digits of a column of a subtraction, relabelled. -/
def relV (x : Vec) : Vec := fun c => x (rot c)

/-- The inverse of `relV`. -/
def unrelV (x : Vec) : Vec := fun c => x (rotInv c)

/-! ## The numbers spelled by the rows -/

/-- The number spelled by row `c` (least significant digit first). -/
def val (n : ℕ) : List Col → List Vec → Fin 3 → ℕ
  | col :: cols, x :: X, c => digit col x c + n * val n cols X c
  | _, _, _ => 0

section Proofs

variable {n : ℕ}

theorem rot_zero : rot 0 = 1 := rfl
theorem rot_one : rot 1 = 2 := rfl
theorem rot_two : rot 2 = 0 := rfl

theorem rot_rotInv (c : Fin 3) : rot (rotInv c) = c := by fin_cases c <;> rfl

theorem rotInv_rot (c : Fin 3) : rotInv (rot c) = c := by fin_cases c <;> rfl

@[simp] theorem relV_unrelV (x : Vec) : relV (unrelV x) = x :=
  funext fun c => by simp only [relV, unrelV, rotInv_rot]

@[simp] theorem unrelV_relV (x : Vec) : unrelV (relV x) = x :=
  funext fun c => by simp only [relV, unrelV, rot_rotInv]

theorem map_unrelV_map_relV (W : List Vec) : (W.map relV).map unrelV = W := by
  simp [List.map_map, Function.comp_def]

theorem map_relV_map_unrelV (W : List Vec) : (W.map unrelV).map relV = W := by
  simp [List.map_map, Function.comp_def]

theorem digit_rel (col : Col) (x : Vec) (c : Fin 3) :
    digit (rel col) (relV x) c = digit col x (rot c) := rfl

/-- Borrows are carries: a subtraction is valid iff the relabelled addition is. -/
theorem subValid_iff : ∀ (b : ℕ) (cols : List Col) (X : List Vec),
    SubValid n b cols X ↔ Valid n b (cols.map rel) (X.map relV)
  | _, [], [] => Iff.rfl
  | _, [], _ :: _ => Iff.rfl
  | _, _ :: _, [] => Iff.rfl
  | b, col :: cols, x :: X => by
    simp only [SubValid, Valid, List.map_cons]
    refine exists_congr (fun b' => and_congr ?_ (subValid_iff b' cols X))
    simp only [allows, digit_rel, rot_zero, rot_one, rot_two]
    omega

theorem relV_mem_loc {col : Col} {j : ℕ} {w : Vec} :
    relV w ∈ loc n (rel col) j ↔ w ∈ loc n col j := by
  rw [mem_loc, mem_loc]
  constructor
  · intro h c
    have := h (rotInv c)
    simp only [rel, relV, rot_rotInv] at this
    exact this
  · intro h c
    exact h (rot c)

theorem map_relV_mem_fills {j : ℕ} : ∀ {cols : List Col} {W : List Vec},
    W.map relV ∈ fills n j (cols.map rel) ↔ W ∈ fills n j cols
  | [], W => by
    rw [List.map_nil, mem_fills_nil, mem_fills_nil, List.map_eq_nil_iff]
  | col :: cols, W => by
    rw [List.map_cons, mem_fills_cons, mem_fills_cons]
    constructor
    · rintro ⟨w, hw, W', hW', h⟩
      cases W with
      | nil => simp at h
      | cons x X =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, relV_mem_loc.1 hw, X, map_relV_mem_fills.1 hW', rfl⟩
    · rintro ⟨w, hw, W', hW', rfl⟩
      exact ⟨relV w, relV_mem_loc.2 hw, W'.map relV, map_relV_mem_fills.2 hW', rfl⟩

theorem mergeL_rel (j : ℕ) : ∀ (cols : List Col) (U W : List Vec),
    mergeL j (cols.map rel) (U.map relV) (W.map relV) = (mergeL j cols U W).map relV
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | col :: cols, u :: U, w :: W => by
    simp only [List.map_cons, mergeL_cons, mergeL_rel j cols U W]
    rfl

/-- `∃!` is preserved by a bijection. -/
theorem existsUnique_iff_of_inv {α β : Type*} (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a)
    (hfg : ∀ b, f (g b) = b) {P : α → Prop} {R : β → Prop} (h : ∀ a, P a ↔ R (f a)) :
    (∃! a, P a) ↔ ∃! b, R b := by
  constructor
  · rintro ⟨a, ha, hu⟩
    refine ⟨f a, (h a).1 ha, fun b hb => ?_⟩
    have : g b = a := hu (g b) ((h (g b)).2 (by rw [hfg]; exact hb))
    rw [← hfg b, this]
  · rintro ⟨b, hb, hu⟩
    refine ⟨g b, (h (g b)).2 (by rw [hfg]; exact hb), fun a ha => ?_⟩
    have : f a = b := hu (f a) ((h a).1 ha)
    rw [← hgf a, this]

theorem subS_iff (cols : List Col) : ∀ (j : ℕ) (U : List Vec),
    SubS n cols j U ↔ S n (cols.map rel) j (U.map relV)
  | 0, X => subValid_iff 0 cols X
  | j + 1, U => by
    simp only [SubS, S]
    refine existsUnique_iff_of_inv (List.map relV) (List.map unrelV) map_unrelV_map_relV
      map_relV_map_unrelV (fun W => and_congr map_relV_mem_fills.symm ?_)
    rw [subS_iff cols j, mergeL_rel]

theorem subLevel_iff (k : ℕ) (cols : List Col) :
    SubLevel n k cols ↔ Level n k (cols.map rel) := by
  unfold SubLevel Level
  constructor
  · rintro ⟨V, hV, hS⟩
    exact ⟨V.map relV, map_relV_mem_fills.2 hV, (subS_iff cols (k - 1) V).1 hS⟩
  · rintro ⟨V, hV, hS⟩
    refine ⟨V.map unrelV, map_relV_mem_fills.1 ?_, (subS_iff cols (k - 1) _).2 ?_⟩
    · rwa [map_relV_map_unrelV]
    · rwa [map_relV_map_unrelV]

theorem rel_subBoundary (t : Cell) : rel (subBoundary t) = boundary t := by
  funext c; fin_cases c <;> rfl

/-- A level-`k` subtraction is the relabelled level-`k` addition. -/
theorem subPuzzle_iff_puzzle (k : ℕ) (cols : List Col) (t : Cell) :
    SubPuzzle n k cols t ↔ Puzzle n k (cols.map rel) t := by
  unfold SubPuzzle Puzzle
  rw [subLevel_iff, List.map_append, List.map_cons, List.map_nil, rel_subBoundary]

theorem digOK_rel {cols : List Col} (hd : DigOK n cols) : DigOK n (cols.map rel) := by
  intro col hcol c d hc
  obtain ⟨col', hcol', rfl⟩ := List.mem_map.1 hcol
  exact hd col' hcol' (rot c) d hc

/-- **Section 4.5**: the Section 4 algorithm, run on the relabelled columns, decides the
level-`k` question for subtraction. -/
theorem subPuzzle_iff (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col) (t : Cell)
    (hd : DigOK n cols) (ht : ∀ d, t = .dig d → d < n) :
    decideLevel n k (cols.map rel ++ [boundary t]) = true ↔ SubPuzzle n k cols t := by
  rw [subPuzzle_iff_puzzle]
  exact puzzle_iff hn k hk _ t (digOK_rel hd) ht

/-! ## What validity means for the numbers -/

/-- Carries exist iff the numbers add up (written sum digits below `n`, blanks' digits below
`n`). -/
theorem valid_iff_val (hn : 0 < n) : ∀ (c : ℕ) (cols : List Col) (X : List Vec),
    DigOK n cols → Bnd n X → X.length = cols.length →
    (Valid n c cols X ↔ val n cols X 0 + val n cols X 1 + c = val n cols X 2)
  | c, [], [], _, _, _ => by simp [Valid, val]
  | _, [], _ :: _, _, _, h => by simp at h
  | _, _ :: _, [], _, _, h => by simp at h
  | c, col :: cols, x :: X, hd, hb, hl => by
    have hd' : DigOK n cols := fun col' h => hd col' (List.mem_cons_of_mem _ h)
    have hb' : Bnd n X := fun x' h => hb x' (List.mem_cons_of_mem _ h)
    have hs : digit col x 2 < n :=
      digit_lt (hd col List.mem_cons_self) (hb x List.mem_cons_self) 2
    simp only [Valid, val, allows]
    constructor
    · rintro ⟨c', h1, h2⟩
      rw [valid_iff_val hn c' cols X hd' hb' (by simpa using hl)] at h2
      rw [← h2, Nat.mul_add, Nat.mul_add]
      omega
    · intro h
      -- the carry out is the quotient
      refine ⟨(digit col x 0 + digit col x 1 + c) / n, ?_, ?_⟩
      · have key : (digit col x 0 + digit col x 1 + c) % n = digit col x 2 := by
          have h' : digit col x 0 + digit col x 1 + c + n * (val n cols X 0 + val n cols X 1) =
              digit col x 2 + n * val n cols X 2 := by rw [Nat.mul_add]; omega
          have := congrArg (· % n) h'
          simp only [Nat.add_mul_mod_self_left] at this
          rw [this, Nat.mod_eq_of_lt hs]
        have := Nat.mod_add_div (digit col x 0 + digit col x 1 + c) n
        omega
      · rw [valid_iff_val hn _ cols X hd' hb' (by simpa using hl)]
        have hdiv := Nat.mod_add_div (digit col x 0 + digit col x 1 + c) n
        have h' : digit col x 0 + digit col x 1 + c + n * (val n cols X 0 + val n cols X 1) =
            digit col x 2 + n * val n cols X 2 := by rw [Nat.mul_add]; omega
        have key : (digit col x 0 + digit col x 1 + c) % n = digit col x 2 := by
          have := congrArg (· % n) h'
          simp only [Nat.add_mul_mod_self_left] at this
          rw [this, Nat.mod_eq_of_lt hs]
        rw [key] at hdiv
        have h3 : n * ((digit col x 0 + digit col x 1 + c) / n + val n cols X 0 + val n cols X 1) =
            n * val n cols X 2 := by rw [Nat.mul_add, Nat.mul_add]; omega
        have := Nat.eq_of_mul_eq_mul_left hn h3
        omega

theorem val_append_one (cols : List Col) (X : List Vec) (col : Col) (x : Vec) (c : Fin 3)
    (hl : X.length = cols.length) :
    val n (cols ++ [col]) (X ++ [x]) c = val n cols X c + n ^ cols.length * digit col x c := by
  induction cols generalizing X with
  | nil =>
    cases X with
    | nil => simp [val]
    | cons _ _ => simp at hl
  | cons col' cols ih =>
    cases X with
    | nil => simp at hl
    | cons x' X =>
      simp only [List.cons_append, val, List.length_cons, Nat.pow_succ]
      rw [ih X (by simpa using hl), Nat.mul_add, Nat.mul_comm (n ^ cols.length) n, Nat.mul_assoc]
      omega

/-- For an instance with top cell `t` (and the boundary column), validity says that the addends
add up to the sum row read with `t` as its leading digit. -/
theorem puzzle_valid_iff_val (hn : 0 < n) (cols : List Col) (t : Cell) (X : List Vec) (x : Vec)
    (hd : DigOK n (cols ++ [boundary t])) (hb : Bnd n (X ++ [x])) (hl : X.length = cols.length) :
    Valid n 0 (cols ++ [boundary t]) (X ++ [x]) ↔
      val n cols X 0 + val n cols X 1 =
        val n cols X 2 + n ^ cols.length * digit (boundary t) x 2 := by
  rw [valid_iff_val hn 0 _ _ hd hb (by simp [hl]), val_append_one cols X _ x 0 hl,
    val_append_one cols X _ x 1 hl, val_append_one cols X _ x 2 hl]
  have h0 : digit (boundary t) x 0 = 0 := rfl
  have h1 : digit (boundary t) x 1 = 0 := rfl
  rw [h0, h1]
  omega

/-- A subtraction is valid iff the numbers satisfy `X - Y - b = Z` (written difference digits
below `n`). -/
theorem subValid_iff_val (hn : 0 < n) (b : ℕ) (cols : List Col) (X : List Vec)
    (hd : DigOK n cols) (hb : Bnd n X) (hl : X.length = cols.length) :
    SubValid n b cols X ↔ (val n cols X 0 : ℤ) - val n cols X 1 - b = val n cols X 2 := by
  have hval : ∀ (cols : List Col) (X : List Vec) (c : Fin 3),
      val n (cols.map rel) (X.map relV) c = val n cols X (rot c) := by
    intro cols
    induction cols with
    | nil => intro X c; rfl
    | cons col cols ih =>
      intro X c
      cases X with
      | nil => rfl
      | cons x X => simp only [List.map_cons, val, ih, digit_rel]
  have hb' : Bnd n (X.map relV) := by
    intro x hx c
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    exact hb x' hx' (rot c)
  rw [subValid_iff, valid_iff_val hn b _ _ (digOK_rel hd) hb' (by simp [hl]), hval, hval, hval,
    rot_zero, rot_one, rot_two]
  omega

/-! ## The fillings are encoded one to one -/

/-- The number of level-`j` blanks of a column. -/
def nb (col : Col) (j : ℕ) : ℕ := (Finset.univ.filter (fun c => col c = .blank j)).card

/-- The number of level-`j` blanks of a list of columns. -/
def nbL (cols : List Col) (j : ℕ) : ℕ := (cols.map (fun col => nb col j)).sum

theorem card_loc (col : Col) (j : ℕ) : (loc n col j).card = n ^ nb col j := by
  unfold loc nb
  rw [Fintype.card_piFinset]
  have e : ∀ c, (if col c = .blank j then range n else ({0} : Finset ℕ)).card =
      if col c = .blank j then n else 1 := by
    intro c; split_ifs <;> simp
  simp only [e]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, Nat.mul_one]

/-- There are exactly `n ^ b` encoded fillings of the `b` blanks of level `j`, one for each
assignment of digits: the encoding by `fills` is one to one (with `mem_fills_cons`, `mem_loc`). -/
theorem card_fills (j : ℕ) : ∀ cols : List Col, (fills n j cols).card = n ^ nbL cols j
  | [] => by simp [fills, nbL]
  | col :: cols => by
    have h := card_filter_fills_cons (n := n) (j := j) (col := col) (cols := cols) (fun _ => True)
    have e : ∀ s : Finset (List Vec), s.filter (fun _ => True) = s :=
      fun s => Finset.filter_true_of_mem (fun _ _ => trivial)
    simp only [e] at h
    rw [h, Finset.sum_const_nat (fun _ _ => rfl), card_fills j cols, card_loc, ← Nat.pow_add]
    rfl

end Proofs

/-! ## An example -/

/-- `_23 - 1_7 = 41_` in base 10, all blanks of level 1 (`523 - 107 = 416`). -/
def subEx : List Col :=
  [![.dig 3, .dig 7, .blank 1], ![.dig 2, .blank 1, .dig 1], ![.blank 1, .dig 1, .dig 4]]

/-- The subtraction has a filling, and the filling is unique (level 2 with no level-2 blank). -/
theorem subEx_solvable : SubPuzzle 10 1 subEx (.dig 0) ∧ SubPuzzle 10 2 subEx (.dig 0) := by
  have hd : DigOK 10 subEx := digOK_of_check (by decide +kernel)
  refine ⟨(subPuzzle_iff (by omega) 1 le_rfl subEx _ hd (fun d h => by cases h; omega)).1 ?_,
    (subPuzzle_iff (by omega) 2 (by omega) subEx _ hd (fun d h => by cases h; omega)).1 ?_⟩
  · decide +kernel
  · decide +kernel

end Bookworm
