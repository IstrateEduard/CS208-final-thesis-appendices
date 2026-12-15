import TilesProof.Bookworm
import Mathlib.Computability.DFA

/-!
# Section 7 of `bookworm_in_p.md`, for a fixed base: the yes-instances form a regular language

For a fixed base `n` and level `k ≥ 1`, read the columns of an instance (least significant
first, the boundary column last) as letters. The level-`k` yes-instances whose written digits are
below `n` form a regular language (`yesLang_isRegular`), in the sense of Mathlib's
`Language.IsRegular` (accepted by a deterministic automaton with finitely many states). The
automaton is the algorithm of Section 4: its state is the set of reachable states of the
level-`(k-1)` machine (for `k = 1`, the state of the level-1 machine), plus a dead state for a
written digit `≥ n` (`dfaSucc`, `dfaOne`). The note derives regularity from Büchi's theorem;
here the automaton is explicit. The variant with the base as part of the input (each column
written bit by bit) is not formalized.
-/

namespace Bookworm

open Finset

/-- A column's written digits are below `n`. -/
def colOK (n : ℕ) (col : Col) : Bool :=
  (List.finRange 3).all (fun c => match col c with
    | .dig d => decide (d < n)
    | .blank _ => true)

theorem colOK_iff {n : ℕ} {col : Col} :
    colOK n col = true ↔ ∀ c d, col c = .dig d → d < n := by
  constructor
  · intro h c d hc
    simp only [colOK, List.all_eq_true] at h
    have := h c (List.mem_finRange c)
    rw [hc] at this
    simpa using this
  · intro h
    simp only [colOK, List.all_eq_true]
    intro c _
    cases hc : col c with
    | dig d => simpa using h c d hc
    | blank _ => rfl

theorem digOK_iff_all {n : ℕ} : ∀ {cols : List Col}, DigOK n cols ↔ cols.all (colOK n) = true
  | [] => by simp [DigOK]
  | col :: cols => by
    rw [List.all_cons, Bool.and_eq_true, ← digOK_iff_all, colOK_iff]
    constructor
    · intro h
      exact ⟨h col List.mem_cons_self, fun col' hc => h col' (List.mem_cons_of_mem _ hc)⟩
    · rintro ⟨h1, h2⟩ col' hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h1
      · exact h2 col' hc

/-- The level-`k` yes-instances in base `n`, as words of columns (boundary column included). -/
def yesLang (n k : ℕ) : Language Col := {cols | DigOK n cols ∧ Level n k cols}

theorem mem_yesLang {n k : ℕ} {cols : List Col} :
    cols ∈ yesLang n k ↔ DigOK n cols ∧ Level n k cols := Iff.rfl

/-- The automaton for level `j + 2`: the reachable states of the level-`(j + 1)` machine
(Section 4.4), or `none` after a bad digit. -/
def dfaSucc (n j : ℕ) : DFA Col (Option (Finset (Q (j + 1)))) where
  step s col := match s with
    | none => none
    | some R => if colOK n col then
        some (R.biUnion (fun g => (loc n col (j + 2)).image (Bookworm.step n (j + 1) g col)))
      else none
  start := some {init (j + 1)}
  accept := {s | ∃ R, s = some R ∧ ∃ g ∈ R, acc (j + 1) g = true}

/-- The automaton for level 1: the state of the level-1 machine, or `none` after a bad digit. -/
def dfaOne (n : ℕ) : DFA Col (Option (Q 1)) where
  step s col := match s with
    | none => none
    | some g => if colOK n col then some (Bookworm.step n 1 g col 0) else none
  start := some (init 1)
  accept := {s | ∃ g, s = some g ∧ g (init 0) ≠ 0}

theorem dfaSucc_none (n j : ℕ) : ∀ cols : List Col, (dfaSucc n j).evalFrom none cols = none
  | [] => rfl
  | _ :: cols => by rw [DFA.evalFrom_cons]; exact dfaSucc_none n j cols

theorem dfaOne_none (n : ℕ) : ∀ cols : List Col, (dfaOne n).evalFrom none cols = none
  | [] => rfl
  | _ :: cols => by rw [DFA.evalFrom_cons]; exact dfaOne_none n cols

theorem dfaSucc_evalFrom (n j : ℕ) : ∀ (cols : List Col) (R : Finset (Q (j + 1))),
    (dfaSucc n j).evalFrom (some R) cols =
      if cols.all (colOK n) then some (reach n (j + 1) R cols) else none
  | [], _ => rfl
  | col :: cols, R => by
    have hr : reach n (j + 1) R (col :: cols) = reach n (j + 1)
        (R.biUnion (fun g => (loc n col (j + 2)).image (Bookworm.step n (j + 1) g col))) cols :=
      rfl
    rw [DFA.evalFrom_cons, hr, List.all_cons]
    by_cases h : colOK n col = true
    · have e : (dfaSucc n j).step (some R) col =
          some (R.biUnion (fun g => (loc n col (j + 2)).image (Bookworm.step n (j + 1) g col))) := by
        show (if colOK n col then _ else none) = _
        rw [if_pos h]
      rw [e, dfaSucc_evalFrom n j cols, h, Bool.true_and]
    · have e : (dfaSucc n j).step (some R) col = none := by
        show (if colOK n col then _ else none) = _
        rw [if_neg h]
      rw [e, dfaSucc_none]
      simp [h]

theorem dfaOne_evalFrom (n : ℕ) : ∀ (cols : List Col) (g : Q 1),
    (dfaOne n).evalFrom (some g) cols =
      if cols.all (colOK n) then some (run n 1 g cols (cols.map (fun _ => 0))) else none
  | [], _ => rfl
  | col :: cols, g => by
    have hr : run n 1 g (col :: cols) ((col :: cols).map (fun _ => 0)) =
        run n 1 (Bookworm.step n 1 g col 0) cols (cols.map (fun _ => 0)) := rfl
    rw [DFA.evalFrom_cons, hr, List.all_cons]
    by_cases h : colOK n col = true
    · have e : (dfaOne n).step (some g) col = some (Bookworm.step n 1 g col 0) := by
        show (if colOK n col then _ else none) = _
        rw [if_pos h]
      rw [e, dfaOne_evalFrom n cols, h, Bool.true_and]
    · have e : (dfaOne n).step (some g) col = none := by
        show (if colOK n col then _ else none) = _
        rw [if_neg h]
      rw [e, dfaOne_none]
      simp [h]

/-- **Section 7, fixed base**: for every base `n ≥ 1` and level `k ≥ 1` the level-`k`
yes-instances form a regular language over the alphabet of columns. -/
theorem yesLang_isRegular {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) :
    (yesLang n k).IsRegular := by
  match k, hk with
  | 1, _ =>
    refine ⟨Option (Q 1), inferInstance, dfaOne n, ?_⟩
    ext cols
    rw [DFA.mem_accepts, mem_yesLang]
    show (dfaOne n).evalFrom (some (init 1)) cols ∈ (dfaOne n).accept ↔ _
    rw [dfaOne_evalFrom]
    by_cases h : cols.all (colOK n) = true
    · have hd := digOK_iff_all.2 h
      rw [if_pos h]
      constructor
      · rintro ⟨g, hg, hne⟩
        cases hg
        exact ⟨hd, (decideLevel_iff hn 1 le_rfl cols hd).1 (decide_eq_true hne)⟩
      · rintro ⟨-, hl⟩
        exact ⟨_, rfl, of_decide_eq_true ((decideLevel_iff hn 1 le_rfl cols hd).2 hl)⟩
    · have hd : ¬ DigOK n cols := fun hd => h (digOK_iff_all.1 hd)
      rw [if_neg h]
      constructor
      · rintro ⟨g, hg, -⟩
        cases hg
      · rintro ⟨h', -⟩
        exact absurd h' hd
  | j + 2, _ =>
    refine ⟨Option (Finset (Q (j + 1))), inferInstance, dfaSucc n j, ?_⟩
    ext cols
    rw [DFA.mem_accepts, mem_yesLang]
    show (dfaSucc n j).evalFrom (some {init (j + 1)}) cols ∈ (dfaSucc n j).accept ↔ _
    rw [dfaSucc_evalFrom]
    by_cases h : cols.all (colOK n) = true
    · have hd := digOK_iff_all.2 h
      rw [if_pos h]
      constructor
      · rintro ⟨R, hR, hacc⟩
        cases hR
        exact ⟨hd, (decideLevel_iff hn (j + 2) (by omega) cols hd).1 (decide_eq_true hacc)⟩
      · rintro ⟨-, hl⟩
        exact ⟨_, rfl,
          of_decide_eq_true ((decideLevel_iff hn (j + 2) (by omega) cols hd).2 hl)⟩
    · have hd : ¬ DigOK n cols := fun hd => h (digOK_iff_all.1 hd)
      rw [if_neg h]
      constructor
      · rintro ⟨R, hR, -⟩
        cases hR
      · rintro ⟨h', -⟩
        exact absurd h' hd

end Bookworm
