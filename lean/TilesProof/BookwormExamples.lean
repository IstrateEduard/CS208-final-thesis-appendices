import TilesProof.Bookworm

/-!
# Section 6 of `bookworm_in_p.md`: the printed level-2 algorithm on the note's examples

The level-2 algorithm printed in the FUN 2026 paper (its Section 6.2), as the note reads it
(Section 6.1): build a graph on (column, carry) and add an edge from carry `b` to carry `b'`
across a column if some filling of the column's level-2 blanks leaves exactly one filling of its
level-1 blanks with carry-in `b` and carry-out `b'`; answer "yes" iff carry `0` before the first
column reaches carry `0` after the boundary column.

On the three examples of Section 6.1 that algorithm answers "yes", while the true answer is "no"
(proved through `puzzle_iff`, the correctness theorem of the Section 4 algorithm, with the
kernel evaluating that algorithm). The true answers of the two Section 6.2 examples ("yes") are
checked the same way. The thesis algorithm of Section 6.2 (`thesisAlg`, as the note reads it)
answers "yes" wrongly on the second example and "no" wrongly on the two Section 6.2 examples
(`thesis_ex2`, `thesis_ex4`, `thesis_ex5`). Both algorithms are only as faithful as the note's
reading of them.
-/

namespace Bookworm

/-- The edge test of the printed algorithm, as read in Section 6.1 of the note. -/
def paperEdge (n : ℕ) (col : Col) (b b' : ℕ) : Prop :=
  ∃ v ∈ loc n col 2, ((loc n col 1).filter (fun w => allows n col (upd col 1 v w) b b')).card = 1

instance (n : ℕ) (col : Col) (b b' : ℕ) : Decidable (paperEdge n col b b') :=
  inferInstanceAs (Decidable (∃ v ∈ loc n col 2,
    ((loc n col 1).filter (fun w => allows n col (upd col 1 v w) b b')).card = 1))

/-- The printed algorithm: is there a path of edges from carry `b` to carry `0`? -/
def paperAlg (n : ℕ) : ℕ → List Col → Bool
  | b, [] => decide (b = 0)
  | b, col :: cols => (List.range 2).any (fun b' => decide (paperEdge n col b b') && paperAlg n b' cols)

/-- A checkable form of `DigOK`. -/
def digCheck (n : ℕ) (cols : List Col) : Bool :=
  cols.all (fun col => (List.finRange 3).all (fun c => match col c with
    | .dig d => decide (d < n)
    | .blank _ => true))

theorem digOK_of_check {n : ℕ} {cols : List Col} (h : digCheck n cols = true) : DigOK n cols := by
  intro col hcol c d hc
  simp only [digCheck, List.all_eq_true] at h
  have := h col hcol c (List.mem_finRange c)
  rw [hc] at this
  simpa using this

/-- The answer of the Section 4 algorithm is the truth (a form of `puzzle_iff` for examples). -/
theorem puzzle_iff_of_check {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {cols : List Col} {t : ℕ}
    (ht : t < n) (hd : digCheck n cols = true) :
    Puzzle n k cols (.dig t) ↔ decideLevel n k (cols ++ [boundary (.dig t)]) = true :=
  (puzzle_iff hn k hk cols (.dig t) (digOK_of_check hd) (fun d hd => by cases hd; exact ht)).symm

/-- `10_ + 10_ = 2_0` in base 10 (all blanks of level 1). -/
def ex1 : List Col :=
  [![.blank 1, .blank 1, .dig 0], ![.dig 0, .dig 0, .blank 1], ![.dig 1, .dig 1, .dig 2]]

/-- `10A + 10_ = 2__` in base 10 (`A` of level 2, the other blanks of level 1). -/
def ex2 : List Col :=
  [![.blank 2, .blank 1, .blank 1], ![.dig 0, .dig 0, .blank 1], ![.dig 1, .dig 1, .dig 2]]

/-- `11 + 1_ = 1__` in base 2 (the top cell is the written `1`). -/
def ex3 : List Col := [![.dig 1, .blank 1, .blank 1], ![.dig 1, .dig 1, .blank 1]]

/-- `1A_ + 10_ = 250` in base 10. -/
def ex4 : List Col :=
  [![.blank 1, .blank 1, .dig 0], ![.blank 2, .dig 0, .dig 5], ![.dig 1, .dig 1, .dig 2]]

/-- `10_ + 10_ = 200` in base 10. -/
def ex5 : List Col :=
  [![.blank 1, .blank 1, .dig 0], ![.dig 0, .dig 0, .dig 0], ![.dig 1, .dig 1, .dig 2]]

/-- Section 6.1, first example: the printed algorithm answers "yes", the level-2 answer is "no"
(the puzzle has 10 solutions). -/
theorem section6_ex1 :
    paperAlg 10 0 (ex1 ++ [boundary (.dig 0)]) = true ∧ ¬ Puzzle 10 2 ex1 (.dig 0) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- Section 6.1, with a level-2 blank: the printed algorithm answers "yes" (take `A = 9`), the
answer is "no" (every choice of `A` leaves 10 solutions). -/
theorem section6_ex2 :
    paperAlg 10 0 (ex2 ++ [boundary (.dig 0)]) = true ∧ ¬ Puzzle 10 2 ex2 (.dig 0) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- Section 6.1, two carry sequences that are each unique: the printed algorithm answers "yes",
the answer is "no" (two solutions, `11 + 10 = 101` and `11 + 11 = 110`). -/
theorem section6_ex3 :
    paperAlg 2 0 (ex3 ++ [boundary (.dig 1)]) = true ∧ ¬ Puzzle 2 2 ex3 (.dig 1) := by
  refine ⟨by decide +kernel, ?_⟩
  rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- Section 6.2: `1A_ + 10_ = 250` is a yes-instance of level 2 (only `A = 5` leaves a unique
solution). -/
theorem section6_ex4 : Puzzle 10 2 ex4 (.dig 0) := by
  rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-- Section 6.2: `10_ + 10_ = 200` is a yes-instance of level 2 (unique solution). -/
theorem section6_ex5 : Puzzle 10 2 ex5 (.dig 0) := by
  rw [puzzle_iff_of_check (by omega) (by omega) (by omega) (by decide +kernel)]
  decide +kernel

/-! ## The thesis algorithm (Section 6.2 of the note)

As the note reads it (Irino's thesis, 2025, proof of Theorem 4.2, literal reading of the pruning
rule): an edge of a column without level-2 blanks is labelled with the number of fillings of
the column with those carries; both edges that leave a carry are set to 0 when both are
non-zero, and every label of 2 or more is set to 0. An edge of a column with a level-2 blank is
labelled 1 if the paper's test (`paperEdge`) holds, else 0. The answer is "yes" iff a path of
edges labelled 1 leads from carry 0 to carry 0. -/

/-- The label of the edge from carry `b` to carry `b'` across a column. -/
def thesisLabel (n : ℕ) (col : Col) (b b' : ℕ) : ℕ :=
  if ∃ c, col c = .blank 2 then (if paperEdge n col b b' then 1 else 0)
  else
    let cnt := fun b1 : ℕ => ((loc n col 1).filter (fun w => allows n col w b b1)).card
    if cnt 0 ≠ 0 ∧ cnt 1 ≠ 0 then 0 else if 2 ≤ cnt b' then 0 else cnt b'

/-- The thesis algorithm: is there a path of edges labelled 1 from carry `b` to carry `0`? -/
def thesisAlg (n : ℕ) : ℕ → List Col → Bool
  | b, [] => decide (b = 0)
  | b, col :: cols =>
    (List.range 2).any (fun b' => decide (thesisLabel n col b b' = 1) && thesisAlg n b' cols)

/-- Section 6.2: on the first example of Section 6.1 the thesis algorithm is right ("no"). -/
theorem thesis_ex1 :
    thesisAlg 10 0 (ex1 ++ [boundary (.dig 0)]) = false ∧ ¬ Puzzle 10 2 ex1 (.dig 0) :=
  ⟨by decide +kernel, section6_ex1.2⟩

/-- Section 6.2, wrong "yes": `10A + 10_ = 2__`. -/
theorem thesis_ex2 :
    thesisAlg 10 0 (ex2 ++ [boundary (.dig 0)]) = true ∧ ¬ Puzzle 10 2 ex2 (.dig 0) :=
  ⟨by decide +kernel, section6_ex2.2⟩

/-- Section 6.2, wrong "no": `1A_ + 10_ = 250` (only `A = 5` leaves a unique solution). -/
theorem thesis_ex4 :
    thesisAlg 10 0 (ex4 ++ [boundary (.dig 0)]) = false ∧ Puzzle 10 2 ex4 (.dig 0) :=
  ⟨by decide +kernel, section6_ex4⟩

/-- Section 6.2, wrong "no" under the literal reading: `10_ + 10_ = 200` (unique solution). -/
theorem thesis_ex5 :
    thesisAlg 10 0 (ex5 ++ [boundary (.dig 0)]) = false ∧ Puzzle 10 2 ex5 (.dig 0) :=
  ⟨by decide +kernel, section6_ex5⟩

end Bookworm
