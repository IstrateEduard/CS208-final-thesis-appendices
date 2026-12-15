import TilesProof.Bookworm

/-!
# Section 8 of `bookworm_in_p.md`: merging the dead level-1 states

The note describes a remedy that the round-4 referee tried in a patched copy of the solver (not
in the project's programs): when the level-1 machine runs under a higher level, merge the
states in which no counter equals 1. Such a state can never lead to "exactly one": its counters
are 0 or 2, so the next state's counters are sums of even numbers, capped (`dead_step`). The
four dead states become one, so the level-1 machine has 6 states instead of 9 (`card_live`).
The referee argued that no answer changes at any level `k ≥ 2`; this file proves it.

The merge is the map `mu1` (a dead state goes to the zero state). The merged machines `stepM`
apply it after every level-1 step, and `mu` pushes it up the levels: a level-`(j+1)` state
counts level-`j` states, and its image counts their images. The merged machines commute with
the merge (`mu_step`), which keeps acceptance (`acc_mu`) and the initial states (`mu_init`).
So the reachable sets of the merged algorithm are the images of the original ones
(`reachM_init`), never larger (`card_reachM_le`), sometimes smaller (`merge_shrinks_ex`), and
every answer is the same (`decideLevelM_eq`, `decideLevelM_iff`). Level 1 itself is not merged:
there the answer reads the counter of carry 0, which may be 2.
-/

namespace Bookworm

open Finset

/-- A level-1 state is dead if no counter equals 1. -/
def dead (g : Q 1) : Prop := ∀ c : Q 0, (g c).val ≠ 1

instance : DecidablePred dead := fun g => inferInstanceAs (Decidable (∀ c : Q 0, (g c).val ≠ 1))

/-- The zero state of level 1. -/
def zeroQ1 : Q 1 := fun _ => 0

/-- Merge the dead level-1 states into the zero state. -/
def mu1 (g : Q 1) : Q 1 := if dead g then zeroQ1 else g

/-- The merge, pushed up the levels: a level-`(j+1)` state is sent to the capped counts of the
merged images of the level-`j` states it counts. -/
def mu : (j : ℕ) → Q j → Q j
  | 0, c => c
  | 1, g => mu1 g
  | j + 2, G => fun p => cap (∑ q : Q (j + 1), if mu (j + 1) q = p then (G q).val else 0)

/-- The machines with the dead level-1 states merged. -/
def stepM (n : ℕ) : (j : ℕ) → Q j → Col → Vec → Q j
  | 0, c, _, _ => c
  | 1, g, col, u => mu1 (step n 1 g col u)
  | j + 2, g, col, u => fun q1 => cap (∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
      if stepM n (j + 1) q0 col (upd col (j + 2) u w) = q1 then (g q0).val else 0)

def reachM (n j : ℕ) : Finset (Q j) → List Col → Finset (Q j)
  | R, [] => R
  | R, col :: cols =>
    reachM n j (R.biUnion (fun g => (loc n col (j + 1)).image (stepM n j g col))) cols

/-- The algorithm of Section 4.4 with the merged machines (levels `k ≥ 2`; level 1 unchanged). -/
def decideLevelM (n : ℕ) : ℕ → List Col → Bool
  | j + 2, cols => decide (∃ g ∈ reachM n (j + 1) {init (j + 1)} cols, acc (j + 1) g = true)
  | k, cols => decideLevel n k cols

/-! ## Level 1 -/

theorem zero_dead : dead zeroQ1 := by
  intro c h
  simp [zeroQ1] at h

/-- The merged level-1 machine reaches only 6 states. -/
theorem card_live : (univ.filter (fun g : Q 1 => ¬ dead g ∨ g = zeroQ1)).card = 6 := by
  decide +kernel

theorem stepM_one_live (n : ℕ) (g : Q 1) (col : Col) (u : Vec) :
    ¬ dead (stepM n 1 g col u) ∨ stepM n 1 g col u = zeroQ1 := by
  show ¬ dead (mu1 _) ∨ mu1 _ = zeroQ1
  unfold mu1
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl h

theorem step_one_zero (n : ℕ) (col : Col) (u : Vec) : step n 1 zeroQ1 col u = zeroQ1 := by
  funext c1
  apply Fin.ext
  show min 2 (∑ w ∈ loc n col 1, ∑ c : Q 0,
    if allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
    then (zeroQ1 c).val else 0) = (zeroQ1 c1).val
  simp [zeroQ1]

/-- Dead states lead only to dead states: their counters are even. -/
theorem dead_step (n : ℕ) {g : Q 1} (h : dead g) (col : Col) (u : Vec) :
    dead (step n 1 g col u) := by
  intro c1 hc
  have heven : ∀ c : Q 0, 2 ∣ (g c).val := by
    intro c
    have h1 := h c
    have h2 := (g c).isLt
    omega
  have hs : 2 ∣ (∑ w ∈ loc n col 1, ∑ c : Q 0,
      if allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
      then (g c).val else 0) := by
    refine Finset.dvd_sum (fun w _ => Finset.dvd_sum (fun c _ => ?_))
    split_ifs
    · exact heven c
    · exact dvd_zero 2
  have hv : ((step n 1 g col u) c1).val = min 2 (∑ w ∈ loc n col 1, ∑ c : Q 0,
      if allows n col (upd col 1 u w) (Fin.val (n := 2) c) (Fin.val (n := 2) c1)
      then (g c).val else 0) := rfl
  omega

theorem mu1_step (n : ℕ) (g : Q 1) (col : Col) (u : Vec) :
    mu1 (step n 1 (mu1 g) col u) = mu1 (step n 1 g col u) := by
  by_cases h : dead g
  · have e : mu1 g = zeroQ1 := if_pos h
    rw [e, step_one_zero]
    unfold mu1
    rw [if_pos zero_dead, if_pos (dead_step n h col u)]
  · have e : mu1 g = g := if_neg h
    rw [e]

theorem acc_one (g : Q 1) : acc 1 g = decide ((g (init 0)).val = 1) := by
  have hA : ∑ q ∈ univ.filter (fun q => acc 0 q = true), (g q).val = (g (init 0)).val := by
    apply Finset.sum_eq_single (init 0)
    · intro b hb hne
      simp [acc] at hb
      exact absurd hb hne
    · intro h; exfalso; apply h; simp [acc]
  show decide (min 2 (∑ q ∈ univ.filter (fun q => acc 0 q = true), (g q).val) = 1) = _
  rw [hA, decide_eq_decide]
  have := (g (init 0)).isLt
  omega

theorem acc_mu1 (g : Q 1) : acc 1 (mu1 g) = acc 1 g := by
  unfold mu1
  split_ifs with h
  · rw [acc_one, acc_one]
    have : (g (init 0)).val ≠ 1 := h (init 0)
    simp [zeroQ1, this]
  · rfl

theorem mu1_init : mu1 (init 1) = init 1 := by
  unfold mu1
  rw [if_neg]
  intro hd
  apply hd (init 0)
  show (if init 0 = init 0 then (1 : Fin 3) else 0).val = 1
  rw [if_pos rfl]
  rfl

/-! ## All levels -/

/-- Counting through two maps. -/
theorem fiber_sum {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (s : α → β) (m : β → γ) (p : γ) (g : α → ℕ) :
    ∑ b : β, ∑ a : α, (if s a = b then g a else 0) * (if m b = p then 1 else 0) =
      ∑ a : α, if m (s a) = p then g a else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (s a)]
  · simp
  · intro b _ hb
    rw [if_neg (fun h => hb h.symm), Nat.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The merged machines commute with the merge. -/
theorem mu_step (n : ℕ) : ∀ (j : ℕ) (g : Q (j + 1)) (col : Col) (u : Vec),
    mu (j + 1) (step n (j + 1) g col u) = stepM n (j + 1) (mu (j + 1) g) col u
  | 0, g, col, u => by
    show mu1 (step n 1 g col u) = mu1 (step n 1 (mu1 g) col u)
    rw [mu1_step]
  | j + 1, G, col, u => by
    funext p1
    apply Fin.ext
    have hL : (mu (j + 1 + 1) (step n (j + 1 + 1) G col u) p1).val =
        min 2 (∑ q1 : Q (j + 1), min 2 (∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
          if step n (j + 1) q0 col (upd col (j + 2) u w) = q1 then (G q0).val else 0) *
            (if mu (j + 1) q1 = p1 then 1 else 0)) := by
      show min 2 _ = _
      congr 1
      refine Finset.sum_congr rfl (fun q1 _ => ?_)
      split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> rfl
    have hR : (stepM n (j + 1 + 1) (mu (j + 1 + 1) G) col u p1).val =
        min 2 (∑ w ∈ loc n col (j + 2), ∑ p0 : Q (j + 1),
          min 2 (∑ q0 : Q (j + 1), if mu (j + 1) q0 = p0 then (G q0).val else 0) *
            (if stepM n (j + 1) p0 col (upd col (j + 2) u w) = p1 then 1 else 0)) := by
      show min 2 _ = _
      congr 1
      refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun p0 _ => ?_))
      split_ifs <;> simp only [Nat.mul_one, Nat.mul_zero] <;> rfl
    have eL : ∑ q1 : Q (j + 1), (∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
          if step n (j + 1) q0 col (upd col (j + 2) u w) = q1 then (G q0).val else 0) *
            (if mu (j + 1) q1 = p1 then 1 else 0) =
        ∑ w ∈ loc n col (j + 2), ∑ q0 : Q (j + 1),
          if mu (j + 1) (step n (j + 1) q0 col (upd col (j + 2) u w)) = p1 then (G q0).val else 0 := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      exact fiber_sum (fun q0 => step n (j + 1) q0 col (upd col (j + 2) u w)) (mu (j + 1)) p1
        (fun q0 => (G q0).val)
    have eR : ∀ w ∈ loc n col (j + 2),
        min 2 (∑ q0 : Q (j + 1),
          if mu (j + 1) (step n (j + 1) q0 col (upd col (j + 2) u w)) = p1 then (G q0).val else 0) =
        min 2 (∑ p0 : Q (j + 1),
          min 2 (∑ q0 : Q (j + 1), if mu (j + 1) q0 = p0 then (G q0).val else 0) *
            (if stepM n (j + 1) p0 col (upd col (j + 2) u w) = p1 then 1 else 0)) := by
      intro w _
      rw [cap_sum]
      congr 1
      simp only [Finset.sum_mul]
      rw [fiber_sum (mu (j + 1)) (fun p0 => stepM n (j + 1) p0 col (upd col (j + 2) u w)) p1
        (fun q0 => (G q0).val)]
      simp only [← mu_step n j]
    rw [hL, hR, cap_sum, eL]
    exact (cap_sum' _ _).symm.trans
      ((congrArg (min 2) (Finset.sum_congr rfl eR)).trans (cap_sum' _ _))

/-- The merge keeps acceptance. -/
theorem acc_mu : ∀ (j : ℕ) (g : Q (j + 1)), acc (j + 1) (mu (j + 1) g) = acc (j + 1) g
  | 0, g => acc_mu1 g
  | j + 1, G => by
    have key : min 2 (∑ P ∈ univ.filter (fun P => acc (j + 1) P = true),
          (mu (j + 1 + 1) G P).val) =
        min 2 (∑ q ∈ univ.filter (fun q => acc (j + 1) q = true), (G q).val) := by
      have e1 : ∀ P, (mu (j + 1 + 1) G P).val =
          min 2 (∑ q : Q (j + 1), if mu (j + 1) q = P then (G q).val else 0) := fun P => rfl
      simp only [e1]
      rw [cap_sum']
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [acc_mu j q]
    rw [Bool.eq_iff_iff, acc_succ_iff, acc_succ_iff, key]

/-- The merge keeps the initial states. -/
theorem mu_init : ∀ j : ℕ, mu (j + 1) (init (j + 1)) = init (j + 1)
  | 0 => mu1_init
  | j + 1 => by
    funext P
    apply Fin.ext
    show min 2 (∑ q : Q (j + 1), if mu (j + 1) q = P then (init (j + 1 + 1) q).val else 0) =
      (init (j + 1 + 1) P).val
    rw [Finset.sum_eq_single (init (j + 1))]
    · rw [mu_init j]
      simp only [init_succ_apply]
      by_cases h : init (j + 1) = P
      · subst h; simp
      · have h' : P ≠ init (j + 1) := fun e => h e.symm
        simp [h, h']
    · intro q _ hq
      rw [init_succ_apply, if_neg hq]
      simp
    · intro h; exact absurd (Finset.mem_univ _) h

theorem reachM_image (n j : ℕ) : ∀ (cols : List Col) (R : Finset (Q (j + 1))),
    reachM n (j + 1) (R.image (mu (j + 1))) cols = (reach n (j + 1) R cols).image (mu (j + 1))
  | [], _ => rfl
  | col :: cols, R => by
    rw [reachM, reach]
    have e : (R.image (mu (j + 1))).biUnion
          (fun g => (loc n col (j + 1 + 1)).image (stepM n (j + 1) g col)) =
        (R.biUnion (fun g => (loc n col (j + 1 + 1)).image (step n (j + 1) g col))).image
          (mu (j + 1)) := by
      ext x
      simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨g', ⟨g, hg, rfl⟩, w, hw, rfl⟩
        exact ⟨step n (j + 1) g col w, ⟨g, hg, w, hw, rfl⟩, mu_step n j g col w⟩
      · rintro ⟨y, ⟨g, hg, w, hw, rfl⟩, rfl⟩
        exact ⟨mu (j + 1) g, ⟨g, hg, rfl⟩, w, hw, (mu_step n j g col w).symm⟩
    rw [e, reachM_image n j cols]

/-- The reachable sets of the merged algorithm are the images of the original ones. -/
theorem reachM_init (n j : ℕ) (cols : List Col) :
    reachM n (j + 1) {init (j + 1)} cols =
      (reach n (j + 1) {init (j + 1)} cols).image (mu (j + 1)) := by
  rw [← reachM_image, Finset.image_singleton, mu_init]

/-- So the merge never makes a reachable set larger. -/
theorem card_reachM_le (n j : ℕ) (cols : List Col) :
    (reachM n (j + 1) {init (j + 1)} cols).card ≤ (reach n (j + 1) {init (j + 1)} cols).card := by
  rw [reachM_init]
  exact Finset.card_image_le

/-- **The merge changes no answer**, at any level. -/
theorem decideLevelM_eq (n : ℕ) : ∀ (k : ℕ) (cols : List Col),
    decideLevelM n k cols = decideLevel n k cols
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, cols => by
    show decide (∃ g ∈ reachM n (j + 1) {init (j + 1)} cols, acc (j + 1) g = true) =
      decide (∃ g ∈ reach n (j + 1) {init (j + 1)} cols, acc (j + 1) g = true)
    rw [reachM_init, decide_eq_decide]
    constructor
    · rintro ⟨g', hg', hacc⟩
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
      exact ⟨g, hg, by rwa [acc_mu] at hacc⟩
    · rintro ⟨g, hg, hacc⟩
      exact ⟨mu (j + 1) g, Finset.mem_image.2 ⟨g, hg, rfl⟩, by rwa [acc_mu]⟩

theorem decideLevelM_iff {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (cols : List Col)
    (hd : DigOK n cols) : decideLevelM n k cols = true ↔ Level n k cols := by
  rw [decideLevelM_eq]
  exact decideLevel_iff hn k hk cols hd

/-- A small case where it makes one smaller (base 2, level 2): column 1 is `[2] + [1] = [1]`,
column 2 is `[2] + 0 = 0` (blanks labelled by level). The original level-1 machine reaches the
states `(2,0)`, `(0,0)`, `(1,0)`, `(0,1)` (counters for carries 0 and 1); the first two are dead
and merge into one. -/
theorem merge_shrinks_ex :
    (reach 2 1 {init 1} [![.blank 2, .blank 1, .blank 1], ![.blank 2, .dig 0, .dig 0]]).card = 4 ∧
    (reachM 2 1 {init 1} [![.blank 2, .blank 1, .blank 1], ![.blank 2, .dig 0, .dig 0]]).card = 3 := by
  decide +kernel

end Bookworm
