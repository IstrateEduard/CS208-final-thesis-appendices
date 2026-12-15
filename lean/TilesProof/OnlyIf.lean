import TilesProof.Construction
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Theorem 3, "only if" direction, for every graph

`research/tiles/tiles_np_complete.md`, Section 6.1. If the board `I(G)` can be cleared without
teleports, then the edges `uv` of `G` for which the solution moves between a tile of `u` and
a tile of `v` form a connected spanning subgraph `H` of `G` in which every vertex has even,
positive degree. (By Euler's theorem such an `H` is a closed trail through every vertex; if
`G` has maximum degree 3, every vertex has degree exactly 2 in `H`, so `H` is a Hamiltonian
cycle: see `onlyIf_maxDegree3`.)

The proof follows the note: every feature on a tile is deleted by exactly one move
("partners", Fact 2), the degree of a tile in the graph of used pairs is its number of
different partners (Fact 3), at most two tiles have odd degree, and the play visits every tile.
-/

namespace TilesProof

open Classical

/-! ## Every feature on a tile is deleted by exactly one move (any board) -/

theorem exists_testBit_of_ne_zero {c : ℕ} (h : c ≠ 0) : ∃ i, c.testBit i = true := by
  by_contra hc
  simp only [not_exists, Bool.not_eq_true] at hc
  exact h (Nat.eq_of_testBit_eq (fun i => by rw [Nat.zero_testBit]; exact hc i))

/-- The moves of a play, each as (from, to, features deleted). -/
def steps : Board → ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | _, _, [] => []
  | b, x, y :: ys => (x, y, common b x y) :: steps (move b x y) y ys

/-- The move `s` is at tile `t` and deletes feature `f`. -/
def DeletesAt (t f : ℕ) (s : ℕ × ℕ × ℕ) : Bool :=
  decide (t = s.1 ∨ t = s.2.1) && s.2.2.testBit f

theorem edges_eq_map_steps : ∀ (b : Board) (x : ℕ) (ys : List ℕ),
    edges x ys = (steps b x ys).map (fun s => s(s.1, s.2.1))
  | _, _, [] => rfl
  | b, x, y :: ys => by
    rw [edges, steps, List.map_cons, edges_eq_map_steps (move b x y) y ys]

/-- **Fact 2, counting form.** In a play that clears the board, a feature that is on a tile at
the start is deleted from it by exactly one move, and a feature that is not on it by none. -/
theorem Plays.count_deletes {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (hc : Cleared b') (t f : ℕ) :
    (steps b x ys).countP (DeletesAt t f) = if (tile b t).testBit f then 1 else 0 := by
  revert hc
  induction h with
  | nil b x =>
    intro hc
    simp [steps, hc t]
  | @cons b x y ys b' hs hp ih =>
    intro hc
    rw [steps, List.countP_cons, ih hc, testBit_move]
    by_cases htx : t = x
    · subst htx
      cases hbt : (tile b t).testBit f <;> cases hby : (tile b y).testBit f <;>
        simp [DeletesAt, common, Nat.testBit_land, hbt, hby]
    · by_cases hty : t = y
      · subst hty
        cases hbx : (tile b x).testBit f <;> cases hbt : (tile b t).testBit f <;>
          simp [DeletesAt, common, Nat.testBit_land, hbx, hbt, htx]
      · simp [DeletesAt, htx, hty]

/-- Each move goes between two different tiles, deletes something, and deletes only features
that were on both of its tiles at the start. -/
theorem Plays.step_props {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {s : ℕ × ℕ × ℕ} (hs : s ∈ steps b x ys) :
    s.1 ≠ s.2.1 ∧ s.2.2 ≠ 0 ∧ ∀ f, s.2.2.testBit f = true →
      (tile b s.1).testBit f = true ∧ (tile b s.2.1).testBit f = true := by
  revert hs
  induction h with
  | nil => intro hs; simp [steps] at hs
  | @cons b x y ys b' hst hp ih =>
    intro hs
    rw [steps, List.mem_cons] at hs
    rcases hs with rfl | hs
    · refine ⟨hst.1, hst.2, fun f hf => ?_⟩
      simpa [common, Nat.testBit_land] using hf
    · obtain ⟨h1, h2, h3⟩ := ih hs
      exact ⟨h1, h2, fun f hf =>
        ⟨testBit_of_testBit_move (h3 f hf).1, testBit_of_testBit_move (h3 f hf).2⟩⟩

theorem two_le_countP {α : Type*} (p : α → Bool) {l : List α} {a c : α} (ha : a ∈ l)
    (hc : c ∈ l) (hac : a ≠ c) (hpa : p a = true) (hpc : p c = true) : 2 ≤ l.countP p := by
  rw [List.countP_eq_length_filter]
  have ha' : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hc' : c ∈ l.filter p := List.mem_filter.mpr ⟨hc, hpc⟩
  generalize l.filter p = l' at ha' hc'
  match l', ha', hc' with
  | [], ha', _ => simp at ha'
  | [d], ha', hc' =>
    simp only [List.mem_singleton] at ha' hc'
    exact absurd (ha'.trans hc'.symm) hac
  | _ :: _ :: _, _, _ => simp

theorem Plays.exists_delete {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (hc : Cleared b') {t f : ℕ} (htf : (tile b t).testBit f = true) :
    ∃ s ∈ steps b x ys, DeletesAt t f s = true := by
  have hcount := h.count_deletes hc t f
  rw [if_pos htf] at hcount
  exact List.countP_pos_iff.mp (by omega)

theorem Plays.delete_unique {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') (hc : Cleared b') {t f : ℕ} {s s' : ℕ × ℕ × ℕ}
    (hs : s ∈ steps b x ys) (hs' : s' ∈ steps b x ys)
    (hd : DeletesAt t f s = true) (hd' : DeletesAt t f s' = true) : s = s' := by
  by_contra hne
  have h2 := two_le_countP (DeletesAt t f) hs hs' hne hd hd'
  have h1 := h.count_deletes hc t f
  split_ifs at h1 <;> omega

/-- The move that deletes `f` at `t` goes to a *partner* `o` that also had `f`. -/
theorem Plays.partner {b : Board} {x : ℕ} {ys : List ℕ} {b' : Board}
    (h : Plays b x ys b') {t f : ℕ} {s : ℕ × ℕ × ℕ} (hs : s ∈ steps b x ys)
    (hd : DeletesAt t f s = true) :
    ∃ o, o ≠ t ∧ s(t, o) ∈ edges x ys ∧ s(t, o) = s(s.1, s.2.1) ∧
      (tile b o).testBit f = true := by
  obtain ⟨h1, -, h3⟩ := h.step_props hs
  simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨ht, hf⟩ := hd
  have hmem : s(s.1, s.2.1) ∈ edges x ys := by
    rw [edges_eq_map_steps b]; exact List.mem_map_of_mem hs
  rcases ht with rfl | rfl
  · exact ⟨s.2.1, fun e => h1 e.symm, hmem, rfl, (h3 f hf).2⟩
  · exact ⟨s.1, h1, by rw [Sym2.eq_swap]; exact hmem, Sym2.eq_swap, (h3 f hf).1⟩

/-- Every used pair comes from a move. -/
theorem mem_edges_iff {b : Board} {x : ℕ} {ys : List ℕ} {e : Sym2 ℕ} :
    e ∈ edges x ys ↔ ∃ s ∈ steps b x ys, s(s.1, s.2.1) = e := by
  rw [edges_eq_map_steps b, List.mem_map]

/-! ## Degrees as numbers of neighbours -/

/-- The neighbours of tile `t` among the tiles `0, …, m - 1` in the graph of used pairs. -/
def nbrs (E : List (Sym2 ℕ)) (m t : ℕ) : Finset ℕ := (Finset.range m).filter (fun u => s(t, u) ∈ E)

theorem countP_eq_card_nbrs {E : List (Sym2 ℕ)} {m t : ℕ} (hnd : E.Nodup)
    (hE : ∀ u, s(t, u) ∈ E → u < m) :
    E.countP (fun e => decide (t ∈ e)) = (nbrs E m t).card := by
  rw [List.countP_eq_length_filter]
  have hnd' : (E.filter (fun e => decide (t ∈ e))).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  have hset : (E.filter (fun e => decide (t ∈ e))).toFinset =
      (nbrs E m t).image (fun u => s(t, u)) := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image, nbrs,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨heE, hte⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hte
      exact ⟨u, ⟨hE u heE, heE⟩, rfl⟩
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩
      exact ⟨hu, Sym2.mem_mk_left t u⟩
  rw [hset, Finset.card_image_of_injective _ (fun u u' huu => Sym2.congr_right.mp huu)]

/-! ## The board I(G): which tiles carry which features -/

/-- A simple graph: symmetric, no loops, edges only between vertices `0, …, n - 1`. -/
structure Graph.Simple (G : Graph) : Prop where
  symm : ∀ u w, G.adj u w = G.adj w u
  irrefl : ∀ u, G.adj u u = false
  lt : ∀ u w, G.adj u w = true → u < G.n ∧ w < G.n

theorem testBit_bit (g f : ℕ) : (bit g).testBit f = decide (g = f) := by
  simp [bit, Nat.testBit_two_pow]

theorem testBit_foldr_mask (G : Graph) (v f : ℕ) : ∀ (l : List ℕ),
    (l.foldr (fun w acc => if G.adj v w then bit (featE G v w) ||| acc else acc) 0).testBit f =
        true ↔ ∃ w ∈ l, G.adj v w = true ∧ featE G v w = f
  | [] => by simp
  | w :: l => by
    have ih := testBit_foldr_mask G v f l
    rw [List.foldr_cons]
    split_ifs with hw
    · rw [Nat.testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_iff, ih]
      simp [hw]
    · rw [ih]; simp [hw]

theorem testBit_edgeMask (G : Graph) (v f : ℕ) :
    (edgeMask G v).testBit f = true ↔ ∃ w, w < G.n ∧ G.adj v w = true ∧ featE G v w = f := by
  rw [edgeMask, testBit_foldr_mask]
  simp [List.mem_range]

theorem testBit_tileA (G : Graph) (v f : ℕ) : (tileA G v).testBit f = true ↔
    featA v = f ∨ featC v = f ∨ ∃ w, w < G.n ∧ G.adj v w = true ∧ featE G v w = f := by
  simp only [tileA, Nat.testBit_lor, Bool.or_eq_true, testBit_bit, decide_eq_true_eq,
    testBit_edgeMask, or_assoc]

theorem testBit_tileB (G : Graph) (v f : ℕ) : (tileB G v).testBit f = true ↔
    featA v = f ∨ featD v = f ∨ ∃ w, w < G.n ∧ G.adj v w = true ∧ featE G v w = f := by
  simp only [tileB, Nat.testBit_lor, Bool.or_eq_true, testBit_bit, decide_eq_true_eq,
    testBit_edgeMask, or_assoc]

theorem testBit_tileC (v f : ℕ) : (tileC v).testBit f = true ↔ featC v = f ∨ featD v = f := by
  simp only [tileC, Nat.testBit_lor, Bool.or_eq_true, testBit_bit, decide_eq_true_eq]

theorem length_boardI (G : Graph) : (boardI G).length = 3 * G.n := by simp [boardI]

theorem tile_boardI (G : Graph) (i : ℕ) :
    tile (boardI G) i = if i < 3 * G.n then tileI G i else 0 := by
  split_ifs with hi
  · simp [tile, boardI, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  · exact tile_of_le _ _ (by rw [length_boardI]; omega)

/-- Which features each tile of `I(G)` carries. -/
theorem testBit_boardI (G : Graph) (t f : ℕ) :
    (tile (boardI G) t).testBit f = true ↔ t < 3 * G.n ∧
      (t % 3 = 0 ∧ (featA (t / 3) = f ∨ featC (t / 3) = f ∨
          ∃ w, w < G.n ∧ G.adj (t / 3) w = true ∧ featE G (t / 3) w = f) ∨
       t % 3 = 1 ∧ (featA (t / 3) = f ∨ featD (t / 3) = f ∨
          ∃ w, w < G.n ∧ G.adj (t / 3) w = true ∧ featE G (t / 3) w = f) ∨
       t % 3 = 2 ∧ (featC (t / 3) = f ∨ featD (t / 3) = f)) := by
  rw [tile_boardI]
  split_ifs with ht
  · unfold tileI
    split_ifs with h0 h1
    · rw [testBit_tileA]; simp [ht, h0]
    · rw [testBit_tileB]; simp [ht, h0, h1]
    · have h2 : t % 3 = 2 := by omega
      rw [testBit_tileC]; simp [ht, h0, h1, h2]
  · simp [ht]

theorem featE_ge (G : Graph) (v w : ℕ) : 3 * G.n ≤ featE G v w :=
  le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem featE_comm (G : Graph) (v w : ℕ) : featE G v w = featE G w v := by
  simp [featE, min_comm, max_comm]

theorem featE_inj (G : Graph) {v w v' w' : ℕ} (hv : v < G.n) (hw : w < G.n) (hv' : v' < G.n)
    (hw' : w' < G.n) (h : featE G v w = featE G v' w') :
    (v = v' ∧ w = w') ∨ (v = w' ∧ w = v') := by
  unfold featE at h
  have hn : 0 < G.n := by omega
  have hmax : max v w < G.n := max_lt hv hw
  have hmax' : max v' w' < G.n := max_lt hv' hw'
  have h' : G.n * min v w + max v w = G.n * min v' w' + max v' w' := by omega
  have hdiv := congrArg (· / G.n) h'
  have hmod := congrArg (· % G.n) h'
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt hmax, Nat.div_eq_of_lt hmax',
    Nat.mul_add_mod, Nat.mod_eq_of_lt hmax, Nat.mod_eq_of_lt hmax', Nat.add_zero] at hdiv hmod
  simp only [Nat.min_def, Nat.max_def] at hdiv hmod
  split_ifs at hdiv hmod <;> omega

/-- A feature of a tile is one of its vertex's own three features or an edge feature. -/
theorem feat_cases (G : Graph) {t f : ℕ} (h : (tile (boardI G) t).testBit f = true) :
    t < 3 * G.n ∧ ((f < 3 * G.n ∧ f / 3 = t / 3) ∨
      ∃ w, w < G.n ∧ G.adj (t / 3) w = true ∧ featE G (t / 3) w = f) := by
  rw [testBit_boardI] at h
  obtain ⟨ht, h⟩ := h
  refine ⟨ht, ?_⟩
  rcases h with ⟨_, hf | hf | hf⟩ | ⟨_, hf | hf | hf⟩ | ⟨_, hf | hf⟩ <;>
    first
    | exact Or.inr hf
    | (left; (try simp only [featA, featC, featD] at hf); omega)

/-- Tiles of two different vertices share at most the feature of the edge between them. -/
theorem cross_share (G : Graph) (hG : G.Simple) {p q f : ℕ} (hpq : p / 3 ≠ q / 3)
    (hp : (tile (boardI G) p).testBit f = true) (hq : (tile (boardI G) q).testBit f = true) :
    f = featE G (p / 3) (q / 3) ∧ G.adj (p / 3) (q / 3) = true := by
  obtain ⟨hp3, hp'⟩ := feat_cases G hp
  obtain ⟨hq3, hq'⟩ := feat_cases G hq
  rcases hp' with ⟨hf1, hf2⟩ | ⟨w1, hw1, ha1, he1⟩ <;>
    rcases hq' with ⟨hf3, hf4⟩ | ⟨w2, hw2, ha2, he2⟩
  · exact absurd (hf2.symm.trans hf4) hpq
  · exfalso; have := featE_ge G (q / 3) w2; omega
  · exfalso; have := featE_ge G (p / 3) w1; omega
  · have hpn : p / 3 < G.n := by omega
    have hqn : q / 3 < G.n := by omega
    rcases featE_inj G hpn hw1 hqn hw2 (he1.trans he2.symm) with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd h1 hpq
    · subst h2; exact ⟨he1.symm, ha1⟩

/-- `C_v` carries only `c_v` and `d_v`. -/
theorem feat_of_C (G : Graph) {t f : ℕ} (h2 : t % 3 = 2)
    (h : (tile (boardI G) t).testBit f = true) : featC (t / 3) = f ∨ featD (t / 3) = f := by
  rw [testBit_boardI] at h
  obtain ⟨_, h⟩ := h
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hf⟩
  · omega
  · omega
  · exact hf

/-- The tiles that carry `a_v`, `c_v`, `d_v`. -/
theorem has_featA (G : Graph) {v t : ℕ} (hv : v < G.n) :
    (tile (boardI G) t).testBit (featA v) = true ↔ t = tA v ∨ t = tB v := by
  rw [testBit_boardI]
  constructor
  · rintro ⟨ht, ⟨h0, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h1, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h2, hf | hf⟩⟩
    · left; (try simp only [featA] at hf); (try simp only [tA]); omega
    · exfalso; (try simp only [featA, featC] at hf); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featA] at hf); omega
    · right; (try simp only [featA] at hf); (try simp only [tB]); omega
    · exfalso; (try simp only [featA, featD] at hf); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featA] at hf); omega
    · exfalso; (try simp only [featA, featC] at hf); omega
    · exfalso; (try simp only [featA, featD] at hf); omega
  · rintro (rfl | rfl)
    · refine ⟨by (try simp only [tA]); omega, Or.inl ⟨by (try simp only [tA]); omega, Or.inl ?_⟩⟩
      (try simp only [tA, featA]); omega
    · refine ⟨by (try simp only [tB]); omega, Or.inr (Or.inl ⟨by (try simp only [tB]); omega, Or.inl ?_⟩)⟩
      (try simp only [tB, featA]); omega

theorem has_featC (G : Graph) {v t : ℕ} (hv : v < G.n) :
    (tile (boardI G) t).testBit (featC v) = true ↔ t = tA v ∨ t = tC v := by
  rw [testBit_boardI]
  constructor
  · rintro ⟨ht, ⟨h0, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h1, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h2, hf | hf⟩⟩
    · exfalso; (try simp only [featA, featC] at hf); omega
    · left; (try simp only [featC] at hf); (try simp only [tA]); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featC] at hf); omega
    · exfalso; (try simp only [featA, featC] at hf); omega
    · exfalso; (try simp only [featC, featD] at hf); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featC] at hf); omega
    · right; (try simp only [featC] at hf); (try simp only [tC]); omega
    · exfalso; (try simp only [featC, featD] at hf); omega
  · rintro (rfl | rfl)
    · refine ⟨by (try simp only [tA]); omega, Or.inl ⟨by (try simp only [tA]); omega, Or.inr (Or.inl ?_)⟩⟩
      (try simp only [tA, featC]); omega
    · refine ⟨by (try simp only [tC]); omega, Or.inr (Or.inr ⟨by (try simp only [tC]); omega, Or.inl ?_⟩)⟩
      (try simp only [tC, featC]); omega

theorem has_featD (G : Graph) {v t : ℕ} (hv : v < G.n) :
    (tile (boardI G) t).testBit (featD v) = true ↔ t = tB v ∨ t = tC v := by
  rw [testBit_boardI]
  constructor
  · rintro ⟨ht, ⟨h0, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h1, hf | hf | ⟨w, hw, -, hf⟩⟩ | ⟨h2, hf | hf⟩⟩
    · exfalso; (try simp only [featA, featD] at hf); omega
    · exfalso; (try simp only [featC, featD] at hf); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featD] at hf); omega
    · exfalso; (try simp only [featA, featD] at hf); omega
    · left; (try simp only [featD] at hf); (try simp only [tB]); omega
    · exfalso; have := featE_ge G (t / 3) w; (try simp only [featD] at hf); omega
    · exfalso; (try simp only [featC, featD] at hf); omega
    · right; (try simp only [featD] at hf); (try simp only [tC]); omega
  · rintro (rfl | rfl)
    · refine ⟨by (try simp only [tB]); omega, Or.inr (Or.inl ⟨by (try simp only [tB]); omega, Or.inr (Or.inl ?_)⟩)⟩
      (try simp only [tB, featD]); omega
    · refine ⟨by (try simp only [tC]); omega, Or.inr (Or.inr ⟨by (try simp only [tC]); omega, Or.inr ?_⟩)⟩
      (try simp only [tC, featD]); omega

/-- The A- and B-tiles of `v` carry every edge feature at `v`. -/
theorem has_featE_AB (G : Graph) {v w t : ℕ} (hv : v < G.n) (hw : w < G.n)
    (hvw : G.adj v w = true) (ht : t = tA v ∨ t = tB v) :
    (tile (boardI G) t).testBit (featE G v w) = true := by
  rw [testBit_boardI]
  rcases ht with rfl | rfl
  · refine ⟨by (try simp only [tA]); omega, Or.inl ⟨by (try simp only [tA]); omega, Or.inr (Or.inr ⟨w, hw, ?_⟩)⟩⟩
    have : tA v / 3 = v := by (try simp only [tA]); omega
    rw [this]; exact ⟨hvw, rfl⟩
  · refine ⟨by (try simp only [tB]); omega, Or.inr (Or.inl ⟨by (try simp only [tB]); omega, Or.inr (Or.inr ⟨w, hw, ?_⟩)⟩)⟩
    have : tB v / 3 = v := by (try simp only [tB]); omega
    rw [this]; exact ⟨hvw, rfl⟩

/-- The tiles that carry `f_vw` are `A_v`, `B_v`, `A_w`, `B_w`. -/
theorem has_featE (G : Graph) (hG : G.Simple) {v w t : ℕ} (hvw : G.adj v w = true) :
    (tile (boardI G) t).testBit (featE G v w) = true ↔
      t = tA v ∨ t = tB v ∨ t = tA w ∨ t = tB w := by
  obtain ⟨hv, hw⟩ := hG.lt v w hvw
  constructor
  · intro h
    obtain ⟨ht, hc⟩ := feat_cases G h
    rcases hc with ⟨hf1, -⟩ | ⟨w1, hw1, -, he⟩
    · exfalso; have := featE_ge G v w; omega
    · have htn : t / 3 < G.n := by omega
      have h2 : t % 3 ≠ 2 := by
        intro h2
        have h' := feat_of_C G h2 h
        have := featE_ge G v w
        (try simp only [featC, featD] at h')
        omega
      rcases featE_inj G htn hw1 hv hw he with ⟨h1, -⟩ | ⟨h1, -⟩
      · (try simp only [tA, tB]); omega
      · (try simp only [tA, tB]); omega
  · rintro (h | h | h | h)
    · exact has_featE_AB G hv hw hvw (Or.inl h)
    · exact has_featE_AB G hv hw hvw (Or.inr h)
    · rw [featE_comm]
      exact has_featE_AB G hw hv (by rw [hG.symm]; exact hvw) (Or.inl h)
    · rw [featE_comm]
      exact has_featE_AB G hw hv (by rw [hG.symm]; exact hvw) (Or.inr h)

/-! ## The subgraph H of edges along which the solution crosses between vertices -/

/-- `u ≠ w` and some move goes between a tile of `u` and a tile of `w`. -/
def crossUsed (E : List (Sym2 ℕ)) (u w : ℕ) : Prop :=
  u ≠ w ∧ ∃ t t', s(t, t') ∈ E ∧ t / 3 = u ∧ t' / 3 = w

theorem crossUsed_symm {E : List (Sym2 ℕ)} {u w : ℕ} (h : crossUsed E u w) : crossUsed E w u := by
  obtain ⟨hne, t, t', hE, ht, ht'⟩ := h
  exact ⟨Ne.symm hne, t', t, by rw [Sym2.eq_swap]; exact hE, ht', ht⟩

/-- Along the play, the vertices of consecutive tiles are equal or joined in `crossUsed`. -/
theorem reach_of_walk (E : List (Sym2 ℕ)) : ∀ (x : ℕ) (ys : List ℕ),
    (∀ e ∈ edges x ys, e ∈ E) →
    ∀ z ∈ x :: ys, Relation.ReflTransGen (crossUsed E) (x / 3) (z / 3)
  | x, [], _, z, hz => by
    rw [List.mem_singleton] at hz; subst hz; exact Relation.ReflTransGen.refl
  | x, y :: ys, hE, z, hz => by
    have hxy : Relation.ReflTransGen (crossUsed E) (x / 3) (y / 3) := by
      by_cases h : x / 3 = y / 3
      · rw [h]
      · exact Relation.ReflTransGen.single ⟨h, x, y, hE _ (by simp [edges]), rfl, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Relation.ReflTransGen.refl
    · exact hxy.trans (reach_of_walk E y ys (fun e he => hE e (by simp [edges, he])) z hz)

/-- A path in a symmetric relation can be walked backwards. -/
theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

/-- Handshake: the sum of the degrees of a symmetric relation without loops is even. -/
theorem even_sum_degrees (n : ℕ) (R : ℕ → ℕ → Prop) (hsymm : ∀ u w, R u w → R w u)
    (hirr : ∀ u, ¬ R u u) :
    Even (∑ w ∈ Finset.range n, ((Finset.range n).filter (R w)).card) := by
  have hsplit : ∀ w ∈ Finset.range n, ((Finset.range n).filter (R w)).card =
      ∑ u ∈ Finset.range n, (if R w u ∧ w < u then 1 else 0) +
      ∑ u ∈ Finset.range n, (if R w u ∧ u < w then 1 else 0) := by
    intro w _
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : R w u
    · have hne : w ≠ u := fun e => hirr w (e ▸ h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · simp [h, hlt, Nat.lt_asymm hlt]
      · simp [h, hlt, Nat.lt_asymm hlt]
    · simp [h]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hswap : ∑ w ∈ Finset.range n, ∑ u ∈ Finset.range n, (if R w u ∧ u < w then 1 else 0) =
      ∑ w ∈ Finset.range n, ∑ u ∈ Finset.range n, (if R w u ∧ w < u then 1 else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _
    by_cases h : w < u
    · by_cases hr : R w u
      · simp [h, hr, hsymm w u hr]
      · have : ¬ R u w := fun h' => hr (hsymm u w h')
        simp [h, hr, this]
    · simp [h]
  rw [hswap]
  exact ⟨_, rfl⟩

section Solution

variable {G : Graph} {x : ℕ} {ys : List ℕ} {b' : Board}

/-- Facts about one solution of `I(G)`, used below. -/
theorem used_lt (hp : Plays (boardI G) x ys b') {t u : ℕ} (h : s(t, u) ∈ edges x ys) :
    t < 3 * G.n ∧ u < 3 * G.n ∧ t ≠ u := by
  obtain ⟨s, hs, he⟩ := (mem_edges_iff (b := boardI G)).mp h
  obtain ⟨h1, h2, h3⟩ := hp.step_props hs
  obtain ⟨g, hg⟩ := exists_testBit_of_ne_zero h2
  have hb := h3 g hg
  have l1 := (feat_cases G hb.1).1
  have l2 := (feat_cases G hb.2).1
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨l1, l2, h1⟩
  · exact ⟨l2, l1, fun e => h1 e.symm⟩

/-- A move between tiles of different vertices `v`, `w` deletes `f_vw` from both. -/
theorem cross_deletes (hG : G.Simple) (hp : Plays (boardI G) x ys b') {s : ℕ × ℕ × ℕ}
    (hs : s ∈ steps (boardI G) x ys) (hne : s.1 / 3 ≠ s.2.1 / 3) :
    s.2.2.testBit (featE G (s.1 / 3) (s.2.1 / 3)) = true ∧
      G.adj (s.1 / 3) (s.2.1 / 3) = true := by
  obtain ⟨-, h2, h3⟩ := hp.step_props hs
  obtain ⟨g, hg⟩ := exists_testBit_of_ne_zero h2
  obtain ⟨hgf, hadj⟩ := cross_share G hG hne (h3 g hg).1 (h3 g hg).2
  exact ⟨hgf ▸ hg, hadj⟩

/-- The move along a used pair `{t, u}` of different vertices deletes `f` at `t` and at `u`,
where `f` is the feature of the edge between their vertices. -/
theorem cross_pair (hG : G.Simple) (hp : Plays (boardI G) x ys b') {t u : ℕ}
    (h : s(t, u) ∈ edges x ys) (hne : t / 3 ≠ u / 3) :
    ∃ s ∈ steps (boardI G) x ys, s(s.1, s.2.1) = s(t, u) ∧
      DeletesAt t (featE G (t / 3) (u / 3)) s = true ∧
      DeletesAt u (featE G (t / 3) (u / 3)) s = true ∧ G.adj (t / 3) (u / 3) = true := by
  obtain ⟨s, hs, he⟩ := (mem_edges_iff (b := boardI G)).mp h
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne' : s.1 / 3 ≠ s.2.1 / 3 := by rw [h1, h2]; exact hne
    obtain ⟨hbit, hadj⟩ := cross_deletes hG hp hs hne'
    rw [h1, h2] at hbit hadj
    refine ⟨s, hs, he, ?_, ?_, hadj⟩ <;>
      simp [DeletesAt, h1, h2, hbit]
  · have hne' : s.1 / 3 ≠ s.2.1 / 3 := by rw [h1, h2]; exact Ne.symm hne
    obtain ⟨hbit, hadj⟩ := cross_deletes hG hp hs hne'
    rw [h1, h2, featE_comm] at hbit
    rw [h1, h2, hG.symm] at hadj
    refine ⟨s, hs, he, ?_, ?_, hadj⟩ <;>
      simp [DeletesAt, h1, h2, hbit]

/-- **Degree of `A_v` and `B_v`.** Let `t` be one of them and `t'` the other; `g` is `c_v` for
`A_v` and `d_v` for `B_v`. Then `t` has degree `2 + (number of vertices w with crossUsed v w)`. -/
theorem degree_AB (hG : G.Simple) (hp : Plays (boardI G) x ys b') (hc : Cleared b')
    {v t t' g : ℕ} (hv : v < G.n)
    (htt' : (t = tA v ∧ t' = tB v ∧ g = featC v) ∨ (t = tB v ∧ t' = tA v ∧ g = featD v)) :
    degree x ys t = 2 + ((Finset.range G.n).filter (crossUsed (edges x ys) v)).card := by
  set E := edges x ys with hEdef
  have hnd : E.Nodup := hp.edges_nodup
  -- basic facts about t, t', g
  have ht3 : t / 3 = v := by rcases htt' with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> (try simp only [tA, tB]) <;> omega
  have ht'3 : t' / 3 = v := by rcases htt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (try simp only [tA, tB]) <;> omega
  have htt'ne : t ≠ t' := by rcases htt' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> (try simp only [tA, tB]) <;> omega
  have htc : t ≠ tC v := by rcases htt' with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> (try simp only [tA, tB, tC]) <;> omega
  have ht'c : t' ≠ tC v := by rcases htt' with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> (try simp only [tA, tB, tC]) <;> omega
  have htAB : t = tA v ∨ t = tB v := by rcases htt' with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hholdA : ∀ o, (tile (boardI G) o).testBit (featA v) = true ↔ o = t ∨ o = t' := by
    intro o; rw [has_featA G hv]
    rcases htt' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> tauto
  have hholdg : ∀ o, (tile (boardI G) o).testBit g = true ↔ o = t ∨ o = tC v := by
    intro o
    rcases htt' with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact has_featC G hv
    · exact has_featD G hv
  have htA : (tile (boardI G) t).testBit (featA v) = true := (hholdA t).mpr (Or.inl rfl)
  have htg : (tile (boardI G) t).testBit g = true := (hholdg t).mpr (Or.inl rfl)
  -- the two partners of t inside its own vertex
  have hEt' : s(t, t') ∈ E := by
    obtain ⟨s, hs, hd⟩ := hp.exists_delete hc htA
    obtain ⟨o, hot, hoE, -, hof⟩ := hp.partner hs hd
    rcases (hholdA o).mp hof with rfl | rfl
    · exact absurd rfl hot
    · exact hoE
  have hEc : s(t, tC v) ∈ E := by
    obtain ⟨s, hs, hd⟩ := hp.exists_delete hc htg
    obtain ⟨o, hot, hoE, -, hof⟩ := hp.partner hs hd
    rcases (hholdg o).mp hof with rfl | rfl
    · exact absurd rfl hot
    · exact hoE
  -- the neighbours of t in other vertices
  let X := (Finset.range (3 * G.n)).filter (fun u => s(t, u) ∈ E ∧ u / 3 ≠ v)
  have hnbrs : nbrs E (3 * G.n) t = insert t' (insert (tC v) X) := by
    ext u
    simp only [nbrs, X, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hu, huE⟩
      by_cases hu3 : u / 3 = v
      · have hut : u ≠ t := fun e => (used_lt hp huE).2.2 e.symm
        rcases htt' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> (try simp only [tA, tB, tC] at *) <;> omega
      · exact Or.inr (Or.inr ⟨hu, huE, hu3⟩)
    · rintro (rfl | rfl | ⟨hu, huE, -⟩)
      · exact ⟨(used_lt hp hEt').2.1, hEt'⟩
      · exact ⟨(used_lt hp hEc).2.1, hEc⟩
      · exact ⟨hu, huE⟩
  have ht'X : t' ∉ insert (tC v) X := by
    simp only [Finset.mem_insert, X, Finset.mem_filter, not_or]
    exact ⟨ht'c, fun h => h.2.2 ht'3⟩
  have hcX : tC v ∉ X := by
    simp only [X, Finset.mem_filter, not_and, not_not]
    intro _ _; (try simp only [tC]); omega
  -- X is in bijection with the vertices w such that crossUsed v w
  have hXcard : X.card = ((Finset.range G.n).filter (crossUsed E v)).card := by
    apply Finset.card_bij (fun u _ => u / 3)
    · intro u hu
      simp only [X, Finset.mem_filter, Finset.mem_range] at hu ⊢
      refine ⟨by omega, Ne.symm hu.2.2, t, u, hu.2.1, ht3, rfl⟩
    · intro u₁ hu₁ u₂ hu₂ h12
      simp only [X, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      by_contra hne
      have hn1 : t / 3 ≠ u₁ / 3 := by rw [ht3]; exact Ne.symm hu₁.2.2
      have hn2 : t / 3 ≠ u₂ / 3 := by rw [ht3]; exact Ne.symm hu₂.2.2
      obtain ⟨s₁, hs₁, he₁, hd₁, -, -⟩ := cross_pair hG hp hu₁.2.1 hn1
      obtain ⟨s₂, hs₂, he₂, hd₂, -, -⟩ := cross_pair hG hp hu₂.2.1 hn2
      rw [h12] at hd₁
      have := hp.delete_unique hc hs₁ hs₂ hd₁ hd₂
      subst this
      exact hne (Sym2.congr_right.mp (he₁.symm.trans he₂))
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_range] at hw
      obtain ⟨hwn, hvw, p, q, hpq, hp3, hq3⟩ := hw
      have hpq3 : p / 3 ≠ q / 3 := by rw [hp3, hq3]; exact hvw
      obtain ⟨s₁, hs₁, he₁, hdp, hdq, hadj⟩ := cross_pair hG hp hpq hpq3
      rw [hp3, hq3] at hdp hdq hadj
      -- p is t or t'
      have hpAB : p = t ∨ p = t' := by
        have hpf : (tile (boardI G) p).testBit (featE G v w) = true := by
          obtain ⟨o, -, -, ho, hof⟩ := hp.partner hs₁ hdq
          -- p carries f_vw, being an endpoint of a move that deletes it
          simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq] at hdp
          have := (hp.step_props hs₁).2.2 _ hdp.2
          rcases hdp.1 with h | h <;> rw [← h] at this
          · exact this.1
          · exact this.2
        rcases (has_featE G hG hadj).mp hpf with h | h | h | h
        · rcases htt' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [h]
        · rcases htt' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [h]
        · exfalso; rw [h] at hp3; (try simp only [tA] at hp3); omega
        · exfalso; rw [h] at hp3; (try simp only [tB] at hp3); omega
      rcases hpAB with hpt | hpt'
      · refine ⟨q, ?_, hq3⟩
        simp only [X, Finset.mem_filter, Finset.mem_range]
        rw [hpt] at hpq
        exact ⟨(used_lt hp hpq).2.1, hpq, by rw [hq3]; exact Ne.symm hvw⟩
      · -- p = t': the move that deletes f_vw at t goes to a tile o of vertex w
        have htf : (tile (boardI G) t).testBit (featE G v w) = true :=
          has_featE_AB G hv hwn hadj htAB
        obtain ⟨s₂, hs₂, hd₂⟩ := hp.exists_delete hc htf
        obtain ⟨o, hot, hoE, ho, hof⟩ := hp.partner hs₂ hd₂
        have hoX : o / 3 = w ∨ o = t' := by
          rcases (has_featE G hG hadj).mp hof with h | h | h | h
          · right
            rcases htt' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
            · exact absurd (h.trans h1.symm) hot
            · exact h.trans h2.symm
          · right
            rcases htt' with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
            · exact h.trans h2.symm
            · exact absurd (h.trans h1.symm) hot
          · left; rw [h]; (try simp only [tA]); omega
          · left; rw [h]; (try simp only [tB]); omega
        rcases hoX with how | hot'
        · refine ⟨o, ?_, how⟩
          simp only [X, Finset.mem_filter, Finset.mem_range]
          exact ⟨(used_lt hp hoE).2.1, hoE, by rw [how]; exact Ne.symm hvw⟩
        · -- o = t' is impossible: the same move would delete f_vw at t' twice
          exfalso
          have hd₂' : DeletesAt p (featE G v w) s₂ = true := by
            simp only [DeletesAt, Bool.and_eq_true, decide_eq_true_eq] at hd₂ ⊢
            refine ⟨?_, hd₂.2⟩
            rw [hpt', ← hot']
            rcases Sym2.eq_iff.mp ho with ⟨-, h2⟩ | ⟨-, h2⟩
            · right; exact h2
            · left; exact h2
          have hs12 := hp.delete_unique hc hs₁ hs₂ hdp hd₂'
          rw [hs12] at he₁
          have hq : s(t, o) = s(p, q) := ho.trans he₁
          rcases Sym2.eq_iff.mp hq with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact htt'ne (h1.trans hpt')
          · rw [← h1, ht3] at hq3; exact hvw hq3
  -- put it together
  unfold degree
  rw [countP_eq_card_nbrs hnd (fun u hu => (used_lt hp hu).2.1), hnbrs,
    Finset.card_insert_of_notMem ht'X, Finset.card_insert_of_notMem hcX, hXcard]
  omega

/-- **Degree of `C_v`** is 2: its neighbours are exactly `A_v` and `B_v`. -/
theorem degree_C (hp : Plays (boardI G) x ys b') (hc : Cleared b') {v : ℕ} (hv : v < G.n) :
    degree x ys (tC v) = 2 := by
  set E := edges x ys
  have hnd : E.Nodup := hp.edges_nodup
  have hCc : (tile (boardI G) (tC v)).testBit (featC v) = true :=
    (has_featC G hv).mpr (Or.inr rfl)
  have hCd : (tile (boardI G) (tC v)).testBit (featD v) = true :=
    (has_featD G hv).mpr (Or.inr rfl)
  have hEA : s(tC v, tA v) ∈ E := by
    obtain ⟨s, hs, hd⟩ := hp.exists_delete hc hCc
    obtain ⟨o, hot, hoE, -, hof⟩ := hp.partner hs hd
    rcases (has_featC G hv).mp hof with rfl | rfl
    · exact hoE
    · exact absurd rfl hot
  have hEB : s(tC v, tB v) ∈ E := by
    obtain ⟨s, hs, hd⟩ := hp.exists_delete hc hCd
    obtain ⟨o, hot, hoE, -, hof⟩ := hp.partner hs hd
    rcases (has_featD G hv).mp hof with rfl | rfl
    · exact hoE
    · exact absurd rfl hot
  have hnbrs : nbrs E (3 * G.n) (tC v) = {tA v, tB v} := by
    ext u
    simp only [nbrs, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨-, huE⟩
      -- the move along {C_v, u} deletes a feature of C_v, which is c_v or d_v
      obtain ⟨s, hs, he⟩ := (mem_edges_iff (b := boardI G)).mp huE
      obtain ⟨h1, h2, h3⟩ := hp.step_props hs
      obtain ⟨g, hg⟩ := exists_testBit_of_ne_zero h2
      have hb := h3 g hg
      have hCg : (tile (boardI G) (tC v)).testBit g = true ∧
          (tile (boardI G) u).testBit g = true := by
        rcases Sym2.eq_iff.mp he with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [← e1, ← e2]; exact hb
        · rw [← e1, ← e2]; exact ⟨hb.2, hb.1⟩
      have hg' := feat_of_C G (by (try simp only [tC]); omega) hCg.1
      have hgcd : g = featC v ∨ g = featD v := by
        have h3 : tC v / 3 = v := by (try simp only [tC]); omega
        rw [h3] at hg'
        rcases hg' with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      have hut : u ≠ tC v := fun e => (used_lt hp huE).2.2 e.symm
      rcases hgcd with rfl | rfl
      · rcases (has_featC G hv).mp hCg.2 with h | h
        · exact Or.inl h
        · exact absurd h hut
      · rcases (has_featD G hv).mp hCg.2 with h | h
        · exact Or.inr h
        · exact absurd h hut
    · rintro (rfl | rfl)
      · exact ⟨(used_lt hp hEA).2.1, hEA⟩
      · exact ⟨(used_lt hp hEB).2.1, hEB⟩
  unfold degree
  rw [countP_eq_card_nbrs hnd (fun u hu => (used_lt hp hu).2.1), hnbrs,
    Finset.card_pair (by (try simp only [tA, tB]); omega)]

end Solution

/-- **Theorem 3, "only if".** If `I(G)` can be cleared without teleports, then the edges along
which the solution crosses between vertices form a subgraph `H` of `G` that is symmetric,
connected on all vertices, and in which every vertex has even degree at least 2. -/
theorem onlyIf (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n) (hsol : Solvable (boardI G)) :
    ∃ H : ℕ → ℕ → Prop,
      (∀ u w, H u w → G.adj u w = true) ∧
      (∀ u w, H u w → H w u) ∧
      (∀ u w, u < G.n → w < G.n → Relation.ReflTransGen H u w) ∧
      (∀ v, v < G.n → Even ((Finset.range G.n).filter (H v)).card ∧
                      2 ≤ ((Finset.range G.n).filter (H v)).card) := by
  obtain ⟨x, ys, b', hp, hc⟩ := hsol
  set E := edges x ys with hEdef
  refine ⟨crossUsed E, ?_, fun u w h => crossUsed_symm h, ?_, ?_⟩
  · -- H is a subgraph of G
    rintro u w ⟨hne, t, t', hE, rfl, rfl⟩
    obtain ⟨-, -, -, -, -, hadj⟩ := cross_pair hG hp hE hne
    exact hadj
  · -- connected: every vertex is reachable from the vertex of the start tile
    have hreach : ∀ v, v < G.n → Relation.ReflTransGen (crossUsed E) (x / 3) v := by
      intro v hv
      have hA : tile (boardI G) (tA v) ≠ 0 := by
        intro h0
        have := (has_featA G hv).mpr (Or.inl rfl)
        rw [h0, Nat.zero_testBit] at this
        exact Bool.false_ne_true this
      have hmem : tA v ∈ x :: ys := by
        rcases hp.visits hc hA with h | h
        · rw [h]; simp
        · exact List.mem_cons_of_mem _ h
      have := reach_of_walk E x ys (fun e he => he) (tA v) hmem
      have h3 : tA v / 3 = v := by (try simp only [tA]); omega
      rwa [h3] at this
    intro u w hu hw
    exact (rtg_symm (fun a b h => crossUsed_symm h) (hreach u hu)).trans (hreach w hw)
  · intro v hv
    -- degrees of A_v and B_v
    have hdeg : ∀ u, u < G.n →
        degree x ys (tA u) = 2 + ((Finset.range G.n).filter (crossUsed E u)).card ∧
        degree x ys (tB u) = 2 + ((Finset.range G.n).filter (crossUsed E u)).card := by
      intro u hu
      exact ⟨degree_AB hG hp hc hu (Or.inl ⟨rfl, rfl, rfl⟩),
             degree_AB hG hp hc hu (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    -- every s_u is even
    have heven : ∀ u, u < G.n → ((Finset.range G.n).filter (crossUsed E u)).card % 2 = 0 := by
      intro u hu
      by_contra hodd
      have hodd' : ((Finset.range G.n).filter (crossUsed E u)).card % 2 = 1 := by omega
      have hA := hp.eq_of_odd_degree (v := tA u) (by rw [(hdeg u hu).1]; omega)
      have hB := hp.eq_of_odd_degree (v := tB u) (by rw [(hdeg u hu).2]; omega)
      -- every other vertex has even s
      have hothers : ∀ w, w < G.n → w ≠ u →
          ((Finset.range G.n).filter (crossUsed E w)).card % 2 = 0 := by
        intro w hw hwu
        by_contra hw2
        have hAw := hp.eq_of_odd_degree (v := tA w) (by rw [(hdeg w hw).1]; omega)
        rcases hAw with h | h <;> rcases hA with h' | h' <;> rcases hB with h'' | h'' <;>
          ((try simp only [tA, tB] at *) <;> omega)
      -- the handshake lemma gives an even sum
      have hsum := even_sum_degrees G.n (crossUsed E) (fun a b h => crossUsed_symm h)
        (fun a h => h.1 rfl)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu)] at hsum
      have hrest : (∑ w ∈ (Finset.range G.n).erase u,
          ((Finset.range G.n).filter (crossUsed E w)).card) % 2 = 0 := by
        rw [Finset.sum_nat_mod]
        rw [Finset.sum_eq_zero]
        · rfl
        · intro w hw
          simp only [Finset.mem_erase, Finset.mem_range] at hw
          exact hothers w hw.2 hw.1
      obtain ⟨k, hk⟩ := hsum
      omega
    -- every s_u is at least 1, by connectivity and n ≥ 2
    have hpos : ∀ u, u < G.n → 1 ≤ ((Finset.range G.n).filter (crossUsed E u)).card := by
      intro u hu
      obtain ⟨w, hw, hwu⟩ : ∃ w, w < G.n ∧ w ≠ u := ⟨if u = 0 then 1 else 0, by split_ifs <;> omega,
        by split_ifs <;> omega⟩
      have hreach : ∀ a, a < G.n → Relation.ReflTransGen (crossUsed E) (x / 3) a := by
        intro a ha
        have hA : tile (boardI G) (tA a) ≠ 0 := by
          intro h0
          have := (has_featA G ha).mpr (Or.inl rfl)
          rw [h0, Nat.zero_testBit] at this
          exact Bool.false_ne_true this
        have hmem : tA a ∈ x :: ys := by
          rcases hp.visits hc hA with h | h
          · rw [h]; simp
          · exact List.mem_cons_of_mem _ h
        have := reach_of_walk E x ys (fun e he => he) (tA a) hmem
        have h3 : tA a / 3 = a := by (try simp only [tA]); omega
        rwa [h3] at this
      have huw : Relation.ReflTransGen (crossUsed E) u w :=
        (rtg_symm (fun a b h => crossUsed_symm h) (hreach u hu)).trans
          (hreach w hw)
      rcases Relation.ReflTransGen.cases_head huw with h | ⟨c, hc', -⟩
      · exact absurd h.symm hwu
      · apply Finset.card_pos.mpr
        refine ⟨c, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hc'⟩
        obtain ⟨-, t, t', hE, -, rfl⟩ := hc'
        have := (used_lt hp hE).2.1
        omega
    have he := heven v hv
    have hp1 := hpos v hv
    exact ⟨Nat.even_iff.mpr he, by omega⟩

/-- **Maximum degree 3.** Then every vertex has degree exactly 2 in `H`: `H` is a connected
spanning subgraph of `G` in which every vertex has degree 2, i.e. a Hamiltonian cycle. -/
theorem onlyIf_maxDegree3 (G : Graph) (hG : G.Simple) (hn : 2 ≤ G.n)
    (hdeg : ∀ v, v < G.n → ((Finset.range G.n).filter (fun w => G.adj v w = true)).card ≤ 3)
    (hsol : Solvable (boardI G)) :
    ∃ H : ℕ → ℕ → Prop,
      (∀ u w, H u w → G.adj u w = true) ∧
      (∀ u w, H u w → H w u) ∧
      (∀ u w, u < G.n → w < G.n → Relation.ReflTransGen H u w) ∧
      (∀ v, v < G.n → ((Finset.range G.n).filter (H v)).card = 2) := by
  obtain ⟨H, hsub, hsymm, hconn, hdegH⟩ := onlyIf G hG hn hsol
  refine ⟨H, hsub, hsymm, hconn, fun v hv => ?_⟩
  have hle : ((Finset.range G.n).filter (H v)).card ≤ 3 :=
    le_trans (Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hsub v w hw.2⟩)) (hdeg v hv)
  obtain ⟨heven, h2⟩ := hdegH v hv
  obtain ⟨k, hk⟩ := heven
  omega

end TilesProof
