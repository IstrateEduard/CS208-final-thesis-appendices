import TilesProof.OnlyIf

/-!
# Theorem 3, "if" direction, for every graph

`research/tiles/tiles_np_complete.md`, Section 6.2. If `v₁, v₂, …, v_k, v₁` is a closed trail
through every vertex of `G` (consecutive vertices adjacent, no edge used twice), then the play
`playI (v₁ :: [v₂, …, v_k])` of `Construction.lean` (A-round, crossing, B-round with detours,
last move) is a teleport-free solution of `I(G)`.

The proof has two parts.

* **Every move is standard.** We walk through the play and keep track of a few facts about the
  current board: the feature each coming move needs is still on both of its tiles.
* **The board ends empty.** Features never interact: whether feature `f` is deleted by a move
  depends only on which tiles hold `f`. So we follow each feature on its own (`evolve`). A
  feature on exactly two tiles disappears as soon as the play moves between those two tiles;
  an edge feature `f_vw` is on four tiles, which the play pairs up.
-/

namespace TilesProof

open Classical

/-! ## Running a list of moves -/

/-- The moves of a play as pairs of tiles. -/
def pairs : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | x, y :: ys => (x, y) :: pairs y ys

/-- The board after the moves, standard or not. -/
def run : Board → ℕ → List ℕ → Board
  | b, _, [] => b
  | b, x, y :: ys => run (move b x y) y ys

/-- Every move of the list is standard on the board it is made on. -/
def AllStd : Board → ℕ → List ℕ → Prop
  | _, _, [] => True
  | b, x, y :: ys => Standard b x y ∧ AllStd (move b x y) y ys

theorem plays_run : ∀ (b : Board) (x : ℕ) (ys : List ℕ), AllStd b x ys →
    Plays b x ys (run b x ys)
  | b, x, [], _ => Plays.nil b x
  | b, x, _ :: ys, h => Plays.cons h.1 (plays_run _ _ ys h.2)

theorem run_append : ∀ (b : Board) (x : ℕ) (l₁ l₂ : List ℕ),
    run b x (l₁ ++ l₂) = run (run b x l₁) (lastTile x l₁) l₂
  | _, _, [], _ => rfl
  | b, x, y :: l₁, l₂ => run_append (move b x y) y l₁ l₂

theorem allStd_append : ∀ (b : Board) (x : ℕ) (l₁ l₂ : List ℕ),
    AllStd b x (l₁ ++ l₂) ↔ AllStd b x l₁ ∧ AllStd (run b x l₁) (lastTile x l₁) l₂
  | b, x, [], l₂ => by simp [AllStd, run, lastTile]
  | b, x, y :: l₁, l₂ => by
    simp only [List.cons_append, AllStd, run, lastTile, allStd_append (move b x y) y l₁ l₂,
      and_assoc]

theorem pairs_append : ∀ (x : ℕ) (l₁ l₂ : List ℕ),
    pairs x (l₁ ++ l₂) = pairs x l₁ ++ pairs (lastTile x l₁) l₂
  | _, [], _ => rfl
  | x, y :: l₁, l₂ => by
    simp only [List.cons_append, pairs, lastTile, pairs_append y l₁ l₂]

theorem lastTile_append : ∀ (x : ℕ) (l₁ l₂ : List ℕ),
    lastTile x (l₁ ++ l₂) = lastTile (lastTile x l₁) l₂
  | _, [], _ => rfl
  | _, y :: l₁, l₂ => lastTile_append y l₁ l₂

theorem pairs_map (g : ℕ → ℕ) : ∀ (x : ℕ) (l : List ℕ),
    pairs (g x) (l.map g) = (pairs x l).map (fun e => (g e.1, g e.2))
  | _, [] => rfl
  | x, y :: l => by simp only [List.map_cons, pairs, pairs_map g y l]

theorem lastTile_map (g : ℕ → ℕ) : ∀ (x : ℕ) (l : List ℕ),
    lastTile (g x) (l.map g) = g (lastTile x l)
  | _, [] => rfl
  | _, y :: l => lastTile_map g y l

theorem mem_edges_of_mem_pairs : ∀ {x : ℕ} {l : List ℕ} {e : ℕ × ℕ},
    e ∈ pairs x l → s(e.1, e.2) ∈ edges x l
  | _, [], _, h => by simp [pairs] at h
  | x, y :: l, e, h => by
    rw [pairs, List.mem_cons] at h
    rcases h with rfl | h
    · simp [edges]
    · exact List.mem_cons_of_mem _ (mem_edges_of_mem_pairs h)

theorem pairs_ne_of_allStd : ∀ {b : Board} {x : ℕ} {ys : List ℕ}, AllStd b x ys →
    ∀ e ∈ pairs x ys, e.1 ≠ e.2
  | _, _, [], _, e, he => by simp [pairs] at he
  | _, _, _ :: _, h, e, he => by
    rw [pairs, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1.1
    · exact pairs_ne_of_allStd h.2 e he

/-! ## Following one feature through a list of moves -/

/-- Which tiles hold a feature after a list of moves, if `h` says which tiles hold it before. -/
def evolve (h : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [] => h
  | e :: P => evolve (fun t => h t && !(decide (t = e.1 ∨ t = e.2) && (h e.1 && h e.2))) P

/-- The board after a list of moves, feature by feature. -/
theorem testBit_run : ∀ (b : Board) (x : ℕ) (ys : List ℕ) (t f : ℕ),
    (tile (run b x ys) t).testBit f = evolve (fun u => (tile b u).testBit f) (pairs x ys) t
  | _, _, [], _, _ => rfl
  | b, x, y :: ys, t, f => by
    have h : (fun u => (tile (move b x y) u).testBit f) =
        (fun u => (tile b u).testBit f && !(decide (u = x ∨ u = y) &&
          ((tile b x).testBit f && (tile b y).testBit f))) :=
      funext (fun u => testBit_move b x y u f)
    rw [run, pairs, evolve, testBit_run (move b x y) y ys t f, h]

theorem evolve_append (h : ℕ → Bool) (P₁ P₂ : List (ℕ × ℕ)) :
    evolve h (P₁ ++ P₂) = evolve (evolve h P₁) P₂ := by
  induction P₁ generalizing h with
  | nil => rfl
  | cons e P₁ ih => exact ih _

/-- Moves between tiles that do not both hold the feature leave it where it is. -/
theorem evolve_frame : ∀ (h : ℕ → Bool) (P : List (ℕ × ℕ)),
    (∀ e ∈ P, ¬ (h e.1 = true ∧ h e.2 = true)) → evolve h P = h
  | _, [], _ => rfl
  | h, e :: P, hP => by
    have he := hP e (by simp)
    have hstep : (fun t => h t && !(decide (t = e.1 ∨ t = e.2) && (h e.1 && h e.2))) = h := by
      funext t
      have : (h e.1 && h e.2) = false := by
        cases h1 : h e.1 <;> cases h2 : h e.2 <;> simp_all
      rw [this]; simp
    rw [evolve, hstep]
    exact evolve_frame h P (fun e' he' => hP e' (List.mem_cons_of_mem _ he'))

/-- Features are only deleted. -/
theorem evolve_le : ∀ (h : ℕ → Bool) (P : List (ℕ × ℕ)) (t : ℕ),
    evolve h P t = true → h t = true
  | _, [], _, ht => ht
  | h, e :: P, t, ht => by
    have := evolve_le _ P t ht
    simp only [Bool.and_eq_true] at this
    exact this.1

theorem evolve_false (P : List (ℕ × ℕ)) (t : ℕ) : evolve (fun _ => false) P t = false := by
  rw [evolve_frame _ P (by simp)]

/-- **A feature on exactly two tiles** disappears once the play moves between them. -/
theorem evolve_pair : ∀ (h : ℕ → Bool) (P : List (ℕ × ℕ)) {p q : ℕ},
    (∀ t, h t = true ↔ t = p ∨ t = q) → p ≠ q → (∀ e ∈ P, e.1 ≠ e.2) →
    (∃ e ∈ P, s(e.1, e.2) = s(p, q)) → ∀ t, evolve h P t = false
  | _, [], _, _, _, _, _, ⟨_, he, _⟩, _ => by simp at he
  | h, e :: P, p, q, hh, hpq, hne, ⟨e', he', hee'⟩, t => by
    by_cases hs : s(e.1, e.2) = s(p, q)
    · have hmem : ∀ u, u = e.1 ∨ u = e.2 ↔ u = p ∨ u = q := by
        intro u
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact or_comm
      have h1 : h e.1 = true := (hh e.1).mpr ((hmem e.1).mp (Or.inl rfl))
      have h2 : h e.2 = true := (hh e.2).mpr ((hmem e.2).mp (Or.inr rfl))
      have hstep : (fun t => h t && !(decide (t = e.1 ∨ t = e.2) && (h e.1 && h e.2))) =
          fun _ => false := by
        funext u
        rw [h1, h2]
        cases hu : h u
        · rfl
        · have : u = e.1 ∨ u = e.2 := (hmem u).mpr ((hh u).mp hu)
          simp [this]
      rw [evolve, hstep, evolve_false]
    · have hstep : (fun t => h t && !(decide (t = e.1 ∨ t = e.2) && (h e.1 && h e.2))) = h := by
        funext u
        have : (h e.1 && h e.2) = false := by
          by_contra hb
          simp only [Bool.not_eq_false, Bool.and_eq_true] at hb
          have a1 := (hh e.1).mp hb.1
          have a2 := (hh e.2).mp hb.2
          have hne' := hne e (by simp)
          apply hs
          rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
          · exact absurd (a1.trans a2.symm) hne'
          · rw [a1, a2]
          · rw [a1, a2, Sym2.eq_swap]
          · exact absurd (a1.trans a2.symm) hne'
        rw [this]; simp
      rw [evolve, hstep]
      refine evolve_pair h P hh hpq (fun e'' h'' => hne e'' (List.mem_cons_of_mem _ h'')) ?_ t
      rcases List.mem_cons.mp he' with rfl | h''
      · exact absurd hee' hs
      · exact ⟨e', h'', hee'⟩

/-- **Two groups of holders that the play never connects** evolve independently. -/
theorem evolve_or : ∀ (h₁ h₂ : ℕ → Bool) (P : List (ℕ × ℕ)),
    (∀ t, ¬ (h₁ t = true ∧ h₂ t = true)) →
    (∀ e ∈ P, ¬ (h₁ e.1 = true ∧ h₂ e.2 = true) ∧ ¬ (h₂ e.1 = true ∧ h₁ e.2 = true)) →
    ∀ t, evolve (fun u => h₁ u || h₂ u) P t = (evolve h₁ P t || evolve h₂ P t)
  | _, _, [], _, _, _ => rfl
  | h₁, h₂, e :: P, hd, hs, t => by
    obtain ⟨s1, s2⟩ := hs e (by simp)
    have hstep : (fun t => (h₁ t || h₂ t) && !(decide (t = e.1 ∨ t = e.2) &&
          ((h₁ e.1 || h₂ e.1) && (h₁ e.2 || h₂ e.2)))) =
        fun t => (h₁ t && !(decide (t = e.1 ∨ t = e.2) && (h₁ e.1 && h₁ e.2))) ||
          (h₂ t && !(decide (t = e.1 ∨ t = e.2) && (h₂ e.1 && h₂ e.2))) := by
      funext u
      have d1 := hd e.1
      have d2 := hd e.2
      by_cases hu : u = e.1 ∨ u = e.2
      · rcases hu with hu | hu <;> rw [hu] <;>
        cases c : h₁ e.2 <;> cases d : h₂ e.2 <;>
        cases a' : h₁ e.1 <;> cases b' : h₂ e.1 <;> simp_all
      · simp [hu]
    rw [evolve, evolve, evolve, hstep]
    refine evolve_or _ _ P ?_ ?_ t
    · intro u ⟨hu1, hu2⟩
      simp only [Bool.and_eq_true] at hu1 hu2
      exact hd u ⟨hu1.1, hu2.1⟩
    · intro e' he'
      obtain ⟨s1', s2'⟩ := hs e' (List.mem_cons_of_mem _ he')
      simp only [Bool.and_eq_true]
      exact ⟨fun h => s1' ⟨h.1.1, h.2.1⟩, fun h => s2' ⟨h.1.1, h.2.1⟩⟩


/-! ## Tiles and moves of `I(G)` -/

theorem tA_div (v : ℕ) : tA v / 3 = v := by unfold tA; omega
theorem tB_div (v : ℕ) : tB v / 3 = v := by unfold tB; omega
theorem tC_div (v : ℕ) : tC v / 3 = v := by unfold tC; omega
theorem tA_ne_tB (v w : ℕ) : tA v ≠ tB w := by unfold tA tB; omega
theorem tA_ne_tC (v w : ℕ) : tA v ≠ tC w := by unfold tA tC; omega
theorem tB_ne_tC (v w : ℕ) : tB v ≠ tC w := by unfold tB tC; omega
theorem tA_inj {v w : ℕ} (h : tA v = tA w) : v = w := by unfold tA at h; omega
theorem tB_inj {v w : ℕ} (h : tB v = tB w) : v = w := by unfold tB at h; omega
theorem featA_lt {G : Graph} {v : ℕ} (hv : v < G.n) : featA v < 3 * G.n := by unfold featA; omega
theorem featC_lt {G : Graph} {v : ℕ} (hv : v < G.n) : featC v < 3 * G.n := by unfold featC; omega
theorem featD_lt {G : Graph} {v : ℕ} (hv : v < G.n) : featD v < 3 * G.n := by unfold featD; omega
theorem featA_div (v : ℕ) : featA v / 3 = v := by unfold featA; omega
theorem featC_div (v : ℕ) : featC v / 3 = v := by unfold featC; omega
theorem featD_div (v : ℕ) : featD v / 3 = v := by unfold featD; omega

theorem testBit_move_of_not_both {b : Board} {x y t f : ℕ}
    (hn : ¬ ((tile b x).testBit f = true ∧ (tile b y).testBit f = true)) :
    (tile (move b x y) t).testBit f = (tile b t).testBit f := by
  rw [testBit_move]
  have : ((tile b x).testBit f && (tile b y).testBit f) = false := by
    cases hx : (tile b x).testBit f <;> cases hy : (tile b y).testBit f <;> simp_all
  rw [this]; simp

theorem testBit_move_kill {b : Board} {x y t f : ℕ} (ht : t = x ∨ t = y)
    (hx : (tile b x).testBit f = true) (hy : (tile b y).testBit f = true) :
    (tile (move b x y) t).testBit f = false := by
  rw [testBit_move, hx, hy]; simp [ht]

theorem false_of_move {b : Board} {x y t f : ℕ} (h : (tile b t).testBit f = false) :
    (tile (move b x y) t).testBit f = false := by
  cases h' : (tile (move b x y) t).testBit f
  · rfl
  · rw [testBit_of_testBit_move h'] at h; exact h

theorem standard_of_witness {b : Board} {x y f : ℕ} (hxy : x ≠ y)
    (hx : (tile b x).testBit f = true) (hy : (tile b y).testBit f = true) : Standard b x y := by
  refine ⟨hxy, fun h0 => ?_⟩
  have : (common b x y).testBit f = true := by simp [common, Nat.testBit_land, hx, hy]
  rw [h0, Nat.zero_testBit] at this
  exact Bool.false_ne_true this

/-- `b` is `I(G)` with some features deleted. -/
def Within (G : Graph) (b : Board) : Prop :=
  ∀ t f, (tile b t).testBit f = true → (tile (boardI G) t).testBit f = true

theorem Within.move {G : Graph} {b : Board} (h : Within G b) (x y : ℕ) : Within G (move b x y) :=
  fun t f ht => h t f (testBit_of_testBit_move ht)

theorem run_le : ∀ (b : Board) (x : ℕ) (ys : List ℕ) (t f : ℕ),
    (tile (run b x ys) t).testBit f = true → (tile b t).testBit f = true
  | _, _, [], _, _, h => h
  | b, x, y :: ys, t, f, h => testBit_of_testBit_move (run_le (move b x y) y ys t f h)

/-- A feature `a_v`, `c_v`, `d_v` (a number below `3n`) is only on tiles of `v`. -/
theorem vertex_feat {G : Graph} {b : Board} (hb : Within G b) {t f : ℕ} (hf : f < 3 * G.n)
    (h : (tile b t).testBit f = true) : f / 3 = t / 3 := by
  obtain ⟨-, h⟩ := feat_cases G (hb t f h)
  rcases h with ⟨-, h⟩ | ⟨w, -, -, hw⟩
  · exact h
  · have := featE_ge G (t / 3) w; omega

/-- A move between tiles of two different vertices keeps every feature of a vertex. -/
theorem move_keeps_vertex {G : Graph} {b : Board} (hb : Within G b) {x y t f : ℕ}
    (hxy : x / 3 ≠ y / 3) (hf : f < 3 * G.n) :
    (tile (move b x y) t).testBit f = (tile b t).testBit f := by
  apply testBit_move_of_not_both
  rintro ⟨h1, h2⟩
  exact hxy ((vertex_feat hb hf h1).symm.trans (vertex_feat hb hf h2))

/-- A move from a tile of vertex `x / 3` keeps every feature of another vertex. -/
theorem move_keeps_other {G : Graph} {b : Board} (hb : Within G b) {x y t f : ℕ}
    (hf : f < 3 * G.n) (hfx : f / 3 ≠ x / 3) :
    (tile (move b x y) t).testBit f = (tile b t).testBit f := by
  apply testBit_move_of_not_both
  rintro ⟨h1, -⟩
  exact hfx (vertex_feat hb hf h1)

/-- A move to or from a C-tile keeps every edge feature (C-tiles hold none). -/
theorem move_keeps_edge {G : Graph} {b : Board} (hb : Within G b) {x y t u v w : ℕ}
    (hu : u < G.n) (hC : x = tC u ∨ y = tC u) :
    (tile (move b x y) t).testBit (featE G v w) = (tile b t).testBit (featE G v w) := by
  apply testBit_move_of_not_both
  rintro ⟨h1, h2⟩
  have hc : (tile (boardI G) (tC u)).testBit (featE G v w) = true := by
    rcases hC with rfl | rfl
    · exact hb _ _ h1
    · exact hb _ _ h2
  have h3 := feat_of_C G (by unfold tC; omega) hc
  rw [tC_div] at h3
  have := featE_ge G v w
  unfold featC featD at h3
  omega

theorem has_featE_A2 (G : Graph) (hG : G.Simple) {v w : ℕ} (hvw : G.adj v w = true) :
    (tile (boardI G) (tA w)).testBit (featE G v w) = true :=
  (has_featE G hG hvw).mpr (Or.inr (Or.inr (Or.inl rfl)))

theorem has_featE_B2 (G : Graph) (hG : G.Simple) {v w : ℕ} (hvw : G.adj v w = true) :
    (tile (boardI G) (tB w)).testBit (featE G v w) = true :=
  (has_featE G hG hvw).mpr (Or.inr (Or.inr (Or.inr rfl)))

theorem has_featE_A1 (G : Graph) (hG : G.Simple) {v w : ℕ} (hvw : G.adj v w = true) :
    (tile (boardI G) (tA v)).testBit (featE G v w) = true :=
  (has_featE G hG hvw).mpr (Or.inl rfl)

theorem has_featE_B1 (G : Graph) (hG : G.Simple) {v w : ℕ} (hvw : G.adj v w = true) :
    (tile (boardI G) (tB v)).testBit (featE G v w) = true :=
  (has_featE G hG hvw).mpr (Or.inr (Or.inl rfl))

/-- The vertices of a trail are vertices of `G`. -/
theorem lt_of_mem_trail {G : Graph} (hG : G.Simple) : ∀ {prev : ℕ} {l : List ℕ},
    (∀ e ∈ pairs prev l, G.adj e.1 e.2 = true) → ∀ w ∈ l, w < G.n
  | _, [], _, w, hw => by simp at hw
  | prev, y :: l, hadj, w, hw => by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hG.lt prev w (hadj (prev, w) (by simp [pairs]))).2
    · exact lt_of_mem_trail hG (fun e he => hadj e (List.mem_cons_of_mem _ he)) w hw

/-- Along a trail, the edge just used has a feature different from all later edges. -/
theorem featE_ne_later {G : Graph} (hG : G.Simple) {prev w : ℕ} {l : List ℕ}
    (hadj : ∀ e ∈ pairs prev (w :: l), G.adj e.1 e.2 = true)
    (hnd : s(prev, w) ∉ edges w l) : ∀ e ∈ pairs w l, featE G e.1 e.2 ≠ featE G prev w := by
  intro e he heq
  have hpw : G.adj prev w = true := hadj (prev, w) (by simp [pairs])
  obtain ⟨hpn, hwn⟩ := hG.lt prev w hpw
  obtain ⟨he1, he2⟩ := hG.lt e.1 e.2 (hadj e (List.mem_cons_of_mem _ he))
  have hm := mem_edges_of_mem_pairs he
  rcases featE_inj G he1 he2 hpn hwn heq with ⟨a, c⟩ | ⟨a, c⟩
  · rw [a, c] at hm; exact hnd hm
  · rw [a, c, Sym2.eq_swap] at hm; exact hnd hm

/-- Two tiles of different vertices share at most the feature of the edge between them. -/
theorem common_of_cross {G : Graph} (hG : G.Simple) {b : Board} (hb : Within G b) {x y : ℕ}
    (hxy : x / 3 ≠ y / 3) {f : ℕ} (h1 : (tile b x).testBit f = true)
    (h2 : (tile b y).testBit f = true) : f = featE G (x / 3) (y / 3) :=
  (cross_share G hG hxy (hb _ _ h1) (hb _ _ h2)).1

section Play

variable {G : Graph}

/-! ## Every move of the play is standard -/

/-- **The A-round** `A_prev → A_{l₁} → A_{l₂} → …` along a trail is legal. It deletes the
feature of each trail edge from the A-tiles of its two ends, and changes nothing else on the
B- and C-tiles, nor any feature of a vertex. -/
theorem aRound (hG : G.Simple) : ∀ (l : List ℕ) (prev : ℕ) (b : Board), Within G b →
    (∀ e ∈ pairs prev l, G.adj e.1 e.2 = true) → (edges prev l).Nodup →
    (∀ e ∈ pairs prev l, (tile b (tA e.1)).testBit (featE G e.1 e.2) = true ∧
      (tile b (tA e.2)).testBit (featE G e.1 e.2) = true) →
    AllStd b (tA prev) (l.map tA) ∧
    (∀ e ∈ pairs prev l,
      (tile (run b (tA prev) (l.map tA)) (tA e.1)).testBit (featE G e.1 e.2) = false ∧
      (tile (run b (tA prev) (l.map tA)) (tA e.2)).testBit (featE G e.1 e.2) = false) ∧
    (∀ t f, t % 3 ≠ 0 → (tile (run b (tA prev) (l.map tA)) t).testBit f = (tile b t).testBit f) ∧
    (∀ t f, f < 3 * G.n →
      (tile (run b (tA prev) (l.map tA)) t).testBit f = (tile b t).testBit f)
  | [], _, _, _, _, _, _ => ⟨trivial, by simp [pairs], fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | w :: l, prev, b, hb, hadj, hnd, hwit => by
    have hpw : G.adj prev w = true := hadj (prev, w) (by simp [pairs])
    have hne : prev ≠ w := by
      rintro rfl; rw [hG.irrefl] at hpw; exact Bool.false_ne_true hpw
    rw [edges, List.nodup_cons] at hnd
    have hsub : ∀ e ∈ pairs w l, e ∈ pairs prev (w :: l) := fun e he => List.mem_cons_of_mem _ he
    have h1 : (tile b (tA prev)).testBit (featE G prev w) = true :=
      (hwit (prev, w) (by simp [pairs])).1
    have h2 : (tile b (tA w)).testBit (featE G prev w) = true :=
      (hwit (prev, w) (by simp [pairs])).2
    have hdiv : tA prev / 3 ≠ tA w / 3 := by rw [tA_div, tA_div]; exact hne
    have hother := featE_ne_later hG hadj hnd.1
    have hkeep : ∀ e ∈ pairs w l, ∀ t, (tile b t).testBit (featE G e.1 e.2) = true →
        (tile (move b (tA prev) (tA w)) t).testBit (featE G e.1 e.2) = true := by
      intro e he t ht
      rw [testBit_move_of_not_both]
      · exact ht
      · rintro ⟨k1, k2⟩
        have := common_of_cross hG hb hdiv k1 k2
        rw [tA_div, tA_div] at this
        exact hother e he this
    obtain ⟨ih1, ih2, ih3, ih4⟩ := aRound hG l w (move b (tA prev) (tA w)) (hb.move _ _)
      (fun e he => hadj e (hsub e he)) hnd.2
      (fun e he => ⟨hkeep e he _ (hwit e (hsub e he)).1, hkeep e he _ (hwit e (hsub e he)).2⟩)
    have hrun : run b (tA prev) ((w :: l).map tA) =
        run (move b (tA prev) (tA w)) (tA w) (l.map tA) := rfl
    refine ⟨⟨standard_of_witness (fun h => hne (tA_inj h)) h1 h2, ih1⟩, ?_, ?_, ?_⟩
    · intro e he
      rw [hrun]
      simp only [pairs, List.mem_cons] at he
      rcases he with rfl | he
      · have k1 : (tile (move b (tA prev) (tA w)) (tA prev)).testBit (featE G prev w) = false :=
          testBit_move_kill (Or.inl rfl) h1 h2
        have k2 : (tile (move b (tA prev) (tA w)) (tA w)).testBit (featE G prev w) = false :=
          testBit_move_kill (Or.inr rfl) h1 h2
        constructor
        · cases hh : (tile (run (move b (tA prev) (tA w)) (tA w) (l.map tA)) (tA prev)).testBit
            (featE G prev w)
          · rfl
          · have := run_le _ _ _ _ _ hh; rw [k1] at this; exact this.symm
        · cases hh : (tile (run (move b (tA prev) (tA w)) (tA w) (l.map tA)) (tA w)).testBit
            (featE G prev w)
          · rfl
          · have := run_le _ _ _ _ _ hh; rw [k2] at this; exact this.symm
      · exact ih2 e he
    · intro t f ht
      rw [hrun, ih3 t f ht]
      have hx : t ≠ tA prev := fun h => ht (by rw [h]; unfold tA; omega)
      have hy : t ≠ tA w := fun h => ht (by rw [h]; unfold tA; omega)
      rw [tile_move_of_ne hx hy]
    · intro t f hf
      rw [hrun, ih4 t f hf]
      exact move_keeps_vertex hb hdiv hf

/-- The three features of vertex `w` are still on their tiles. -/
def Intact (b : Board) (w : ℕ) : Prop :=
  (tile b (tA w)).testBit (featA w) = true ∧ (tile b (tB w)).testBit (featA w) = true ∧
  (tile b (tA w)).testBit (featC w) = true ∧ (tile b (tC w)).testBit (featC w) = true ∧
  (tile b (tB w)).testBit (featD w) = true ∧ (tile b (tC w)).testBit (featD w) = true

theorem Intact.of_eq {b b' : Board} {w : ℕ} (h : Intact b w)
    (heq : ∀ t f, f / 3 = w → (tile b' t).testBit f = (tile b t).testBit f) : Intact b' w := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (rw [heq _ _ (featA_div w)]; assumption)
  | (rw [heq _ _ (featC_div w)]; assumption)
  | (rw [heq _ _ (featD_div w)]; assumption)

theorem intact_boardI (G : Graph) {w : ℕ} (hw : w < G.n) : Intact (boardI G) w :=
  ⟨(has_featA G hw).mpr (Or.inl rfl), (has_featA G hw).mpr (Or.inr rfl),
   (has_featC G hw).mpr (Or.inl rfl), (has_featC G hw).mpr (Or.inr rfl),
   (has_featD G hw).mpr (Or.inl rfl), (has_featD G hw).mpr (Or.inr rfl)⟩

theorem bRound_last : ∀ (ws seen : List ℕ) (prev : ℕ),
    lastTile (tB prev) (bRound ws seen) = tB (lastTile prev ws)
  | [], _, _ => rfl
  | w :: ws, seen, _ => by
    rw [bRound]
    split_ifs
    · exact bRound_last ws seen w
    · rw [lastTile_append]; exact bRound_last ws (w :: seen) w

/-- **The B-round with detours** is legal, provided the feature of each coming trail edge is
still on its two B-tiles and already gone from its two A-tiles, and every vertex still to be
detoured has its three own features. It keeps the feature `a_u` of every vertex `u` seen
before. -/
theorem bRoundStd (hG : G.Simple) : ∀ (ws seen : List ℕ) (prev : ℕ) (b : Board), Within G b →
    (∀ e ∈ pairs prev ws, G.adj e.1 e.2 = true) → (edges prev ws).Nodup →
    (∀ e ∈ pairs prev ws, (tile b (tB e.1)).testBit (featE G e.1 e.2) = true ∧
      (tile b (tB e.2)).testBit (featE G e.1 e.2) = true) →
    (∀ e ∈ pairs prev ws, (tile b (tA e.1)).testBit (featE G e.1 e.2) = false ∧
      (tile b (tA e.2)).testBit (featE G e.1 e.2) = false) →
    (∀ w ∈ ws, w ∉ seen → Intact b w) →
    AllStd b (tB prev) (bRound ws seen) ∧
    ∀ u ∈ seen, u < G.n → ∀ t,
      (tile (run b (tB prev) (bRound ws seen)) t).testBit (featA u) = (tile b t).testBit (featA u)
  | [], _, _, _, _, _, _, _, _, _ => ⟨trivial, fun _ _ _ _ => rfl⟩
  | w :: ws, seen, prev, b, hb, hadj, hnd, hwitB, hnoA, hint => by
    have hpw : G.adj prev w = true := hadj (prev, w) (by simp [pairs])
    have hne : prev ≠ w := by
      rintro rfl; rw [hG.irrefl] at hpw; exact Bool.false_ne_true hpw
    have hwn : w < G.n := (hG.lt prev w hpw).2
    rw [edges, List.nodup_cons] at hnd
    have hsub : ∀ e ∈ pairs w ws, e ∈ pairs prev (w :: ws) :=
      fun e he => List.mem_cons_of_mem _ he
    have h1 : (tile b (tB prev)).testBit (featE G prev w) = true :=
      (hwitB (prev, w) (by simp [pairs])).1
    have h2 : (tile b (tB w)).testBit (featE G prev w) = true :=
      (hwitB (prev, w) (by simp [pairs])).2
    have hdiv : tB prev / 3 ≠ tB w / 3 := by rw [tB_div, tB_div]; exact hne
    have hstd1 : Standard b (tB prev) (tB w) := standard_of_witness (fun h => hne (tB_inj h)) h1 h2
    have hother := featE_ne_later hG hadj hnd.1
    -- the board after the move B_prev → B_w
    have hb₁ : Within G (move b (tB prev) (tB w)) := hb.move _ _
    have hkeepB : ∀ e ∈ pairs w ws, ∀ t, (tile b t).testBit (featE G e.1 e.2) = true →
        (tile (move b (tB prev) (tB w)) t).testBit (featE G e.1 e.2) = true := by
      intro e he t ht
      rw [testBit_move_of_not_both]
      · exact ht
      · rintro ⟨k1, k2⟩
        have := common_of_cross hG hb hdiv k1 k2
        rw [tB_div, tB_div] at this
        exact hother e he this
    have hvert1 : ∀ t f, f < 3 * G.n →
        (tile (move b (tB prev) (tB w)) t).testBit f = (tile b t).testBit f :=
      fun t f hf => move_keeps_vertex hb hdiv hf
    have hnoA1 : ∀ e ∈ pairs w ws,
        (tile (move b (tB prev) (tB w)) (tA e.1)).testBit (featE G e.1 e.2) = false ∧
        (tile (move b (tB prev) (tB w)) (tA e.2)).testBit (featE G e.1 e.2) = false :=
      fun e he => ⟨false_of_move (hnoA e (hsub e he)).1, false_of_move (hnoA e (hsub e he)).2⟩
    have hint1 : ∀ w' ∈ ws, w' ∉ seen → w' < G.n → Intact (move b (tB prev) (tB w)) w' := by
      intro w' hw' hs hw'n
      refine (hint w' (List.mem_cons_of_mem _ hw') hs).of_eq (fun t f hf => hvert1 t f ?_)
      have := featD_lt hw'n; unfold featD at this; omega
    have hwsn : ∀ w' ∈ ws, w' < G.n :=
      lt_of_mem_trail hG (fun e he => hadj e (hsub e he))
    rw [bRound]
    split_ifs with hw
    · -- `w` was seen before: no detour
      have hw' : w ∈ seen := by simpa using hw
      obtain ⟨ih1, ih2⟩ := bRoundStd hG ws seen w (move b (tB prev) (tB w)) hb₁
        (fun e he => hadj e (hsub e he)) hnd.2
        (fun e he => ⟨hkeepB e he _ (hwitB e (hsub e he)).1, hkeepB e he _ (hwitB e (hsub e he)).2⟩)
        hnoA1 (fun w' hw' hs => hint1 w' hw' hs (hwsn w' hw'))
      refine ⟨⟨hstd1, ih1⟩, fun u hu hun t => ?_⟩
      show (tile (run (move b (tB prev) (tB w)) (tB w) (bRound ws seen)) t).testBit (featA u) = _
      rw [ih2 u hu hun t, hvert1 t _ (featA_lt hun)]
    · -- first visit of `w`: the detour B_w → C_w → A_w → B_w
      have hw' : w ∉ seen := by simpa using hw
      obtain ⟨iA, iA', iC, iC', iD, iD'⟩ := (hint w (by simp) hw').of_eq
        (fun t f hf => hvert1 t f (by
          have : f < 3 * w + 3 := by omega
          have : 3 * w + 3 ≤ 3 * G.n := by omega
          omega))
      -- the three moves of the detour
      have hBC : tB w ≠ tC w := tB_ne_tC w w
      have hCA : tC w ≠ tA w := fun h => tA_ne_tC w w h.symm
      have hAB : tA w ≠ tB w := tA_ne_tB w w
      set b₁ := move b (tB prev) (tB w) with hb₁def
      set b₂ := move b₁ (tB w) (tC w) with hb₂def
      set b₃ := move b₂ (tC w) (tA w) with hb₃def
      set b₄ := move b₃ (tA w) (tB w) with hb₄def
      have hb₂ : Within G b₂ := hb₁.move _ _
      have hb₃ : Within G b₃ := hb₂.move _ _
      have hb₄ : Within G b₄ := hb₃.move _ _
      -- c_w and a_w survive the first detour moves
      have hc2 : ∀ t, (tile b₂ t).testBit (featC w) = (tile b₁ t).testBit (featC w) := by
        intro t
        apply testBit_move_of_not_both
        rintro ⟨k1, -⟩
        rcases (has_featC G hwn).mp (hb₁ _ _ k1) with h | h
        · exact tA_ne_tB w w h.symm
        · exact tB_ne_tC w w h
      have ha2 : ∀ t, (tile b₂ t).testBit (featA w) = (tile b₁ t).testBit (featA w) := by
        intro t
        apply testBit_move_of_not_both
        rintro ⟨-, k2⟩
        rcases (has_featA G hwn).mp (hb₁ _ _ k2) with h | h
        · exact tA_ne_tC w w h.symm
        · exact tB_ne_tC w w h.symm
      have ha3 : ∀ t, (tile b₃ t).testBit (featA w) = (tile b₂ t).testBit (featA w) := by
        intro t
        apply testBit_move_of_not_both
        rintro ⟨k1, -⟩
        rcases (has_featA G hwn).mp (hb₂ _ _ k1) with h | h
        · exact tA_ne_tC w w h.symm
        · exact tB_ne_tC w w h.symm
      have hstd2 : Standard b₁ (tB w) (tC w) := standard_of_witness hBC iD iD'
      have hstd3 : Standard b₂ (tC w) (tA w) :=
        standard_of_witness hCA (by rw [hc2]; exact iC') (by rw [hc2]; exact iC)
      have hstd4 : Standard b₃ (tA w) (tB w) :=
        standard_of_witness hAB (by rw [ha3, ha2]; exact iA) (by rw [ha3, ha2]; exact iA')
      -- what the recursive call needs
      have hkeepB4 : ∀ e ∈ pairs w ws, (tile b₄ (tB e.1)).testBit (featE G e.1 e.2) = true ∧
          (tile b₄ (tB e.2)).testBit (featE G e.1 e.2) = true := by
        intro e he
        have hadje := hadj e (hsub e he)
        obtain ⟨he1, he2⟩ := hG.lt e.1 e.2 hadje
        -- A_w does not hold the feature of e
        have hnA : (tile b₃ (tA w)).testBit (featE G e.1 e.2) = false := by
          cases hh : (tile b₃ (tA w)).testBit (featE G e.1 e.2)
          · rfl
          · exfalso
            have k := testBit_of_testBit_move (testBit_of_testBit_move hh)
            rcases (has_featE G hG hadje).mp (hb₁ _ _ k) with h | h | h | h
            · have : (tile b₁ (tA w)).testBit (featE G e.1 e.2) = false := by
                rw [tA_inj h]; exact (hnoA1 e he).1
              rw [this] at k; exact Bool.false_ne_true k
            · exact tA_ne_tB w e.1 h
            · have : (tile b₁ (tA w)).testBit (featE G e.1 e.2) = false := by
                rw [tA_inj h]; exact (hnoA1 e he).2
              rw [this] at k; exact Bool.false_ne_true k
            · exact tA_ne_tB w e.2 h
        have step : ∀ t, (tile b₄ t).testBit (featE G e.1 e.2) =
            (tile b₁ t).testBit (featE G e.1 e.2) := by
          intro t
          rw [hb₄def, testBit_move_of_not_both (by rw [hnA]; simp), hb₃def,
            move_keeps_edge hb₂ hwn (Or.inl rfl), hb₂def, move_keeps_edge hb₁ hwn (Or.inr rfl)]
        rw [step, step]
        exact ⟨hkeepB e he _ (hwitB e (hsub e he)).1, hkeepB e he _ (hwitB e (hsub e he)).2⟩
      have hnoA4 : ∀ e ∈ pairs w ws, (tile b₄ (tA e.1)).testBit (featE G e.1 e.2) = false ∧
          (tile b₄ (tA e.2)).testBit (featE G e.1 e.2) = false :=
        fun e he => ⟨false_of_move (false_of_move (false_of_move (hnoA1 e he).1)),
          false_of_move (false_of_move (false_of_move (hnoA1 e he).2))⟩
      have hother4 : ∀ t f, f < 3 * G.n → f / 3 ≠ w →
          (tile b₄ t).testBit f = (tile b₁ t).testBit f := by
        intro t f hf hfw
        rw [hb₄def, move_keeps_other hb₃ hf (by rw [tA_div]; exact hfw),
          hb₃def, move_keeps_other hb₂ hf (by rw [tC_div]; exact hfw),
          hb₂def, move_keeps_other hb₁ hf (by rw [tB_div]; exact hfw)]
      have hint4 : ∀ w' ∈ ws, w' ∉ w :: seen → Intact b₄ w' := by
        intro w' hw'' hs
        have hw'n := hwsn w' hw''
        have hs' : w' ∉ seen := fun h => hs (List.mem_cons_of_mem _ h)
        have hww : w' ≠ w := fun h => hs (h ▸ List.mem_cons_self)
        refine (hint1 w' hw'' hs' hw'n).of_eq (fun t f hf => hother4 t f ?_ (by rw [hf]; exact hww))
        have := featD_lt hw'n; unfold featD at this; omega
      obtain ⟨ih1, ih2⟩ := bRoundStd hG ws (w :: seen) w b₄ hb₄
        (fun e he => hadj e (hsub e he)) hnd.2 hkeepB4 hnoA4 hint4
      refine ⟨⟨hstd1, hstd2, hstd3, hstd4, ih1⟩, fun u hu hun t => ?_⟩
      show (tile (run b₄ (tB w) (bRound ws (w :: seen))) t).testBit (featA u) = _
      have huw : u ≠ w := fun h => hw' (h ▸ hu)
      rw [ih2 u (List.mem_cons_of_mem _ hu) hun t,
        hother4 t _ (featA_lt hun) (by rw [featA_div]; exact huw), hvert1 t _ (featA_lt hun)]

theorem allStd_append_of {b : Board} {x x' : ℕ} {l₁ l₂ : List ℕ} (h₁ : AllStd b x l₁)
    (hx : lastTile x l₁ = x') (h₂ : AllStd (run b x l₁) x' l₂) : AllStd b x (l₁ ++ l₂) :=
  (allStd_append b x l₁ l₂).mpr ⟨h₁, by rw [hx]; exact h₂⟩

/-- **Every move of the play of Section 6.2 is standard**, for a closed trail
`v₁, rest…, v₁` of `G` that uses no edge twice. -/
theorem play_std (hG : G.Simple) (v₁ : ℕ) (rest : List ℕ)
    (hadj : ∀ e ∈ pairs v₁ (rest ++ [v₁]), G.adj e.1 e.2 = true)
    (hnd : (edges v₁ (rest ++ [v₁])).Nodup) :
    AllStd (boardI G) (tA v₁)
      ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++ bRound (rest ++ [v₁]) [v₁] ++ [tA v₁]) := by
  have hlast : lastTile v₁ (rest ++ [v₁]) = v₁ := by rw [lastTile_append]; rfl
  have hv₁ : v₁ < G.n := lt_of_mem_trail hG hadj v₁ (by simp)
  have hb0 : Within G (boardI G) := fun _ _ h => h
  have hwsn := lt_of_mem_trail hG hadj
  -- the A-round
  obtain ⟨hA1, hA2, hA3, hA4⟩ := aRound hG (rest ++ [v₁]) v₁ (boardI G) hb0 hadj hnd
    (fun e he => ⟨has_featE_A1 G hG (hadj e he), has_featE_A2 G hG (hadj e he)⟩)
  have hlA : lastTile (tA v₁) ((rest ++ [v₁]).map tA) = tA v₁ := by rw [lastTile_map, hlast]
  have hbA : Within G (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) :=
    fun t f h => run_le _ _ _ t f h
  -- the crossing A_v₁ → C_v₁ → B_v₁
  have hcA : (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tA v₁)).testBit
      (featC v₁) = true := by
    rw [hA4 _ _ (featC_lt hv₁)]; exact (has_featC G hv₁).mpr (Or.inl rfl)
  have hcC : (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tC v₁)).testBit
      (featC v₁) = true := by
    rw [hA4 _ _ (featC_lt hv₁)]; exact (has_featC G hv₁).mpr (Or.inr rfl)
  have hstdX1 := standard_of_witness (tA_ne_tC v₁ v₁) hcA hcC
  have hbX1 := hbA.move (tA v₁) (tC v₁)
  have hdX1 : ∀ t, (tile (move (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tA v₁) (tC v₁))
      t).testBit (featD v₁) =
      (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) t).testBit (featD v₁) := by
    intro t
    apply testBit_move_of_not_both
    rintro ⟨k1, -⟩
    rcases (has_featD G hv₁).mp (hbA _ _ k1) with h | h
    · exact tA_ne_tB _ _ h
    · exact tA_ne_tC _ _ h
  have hdC : (tile (move (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tA v₁) (tC v₁))
      (tC v₁)).testBit (featD v₁) = true := by
    rw [hdX1, hA4 _ _ (featD_lt hv₁)]; exact (has_featD G hv₁).mpr (Or.inr rfl)
  have hdB : (tile (move (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tA v₁) (tC v₁))
      (tB v₁)).testBit (featD v₁) = true := by
    rw [hdX1, hA4 _ _ (featD_lt hv₁)]; exact (has_featD G hv₁).mpr (Or.inl rfl)
  have hstdX2 := standard_of_witness (fun h => tB_ne_tC v₁ v₁ h.symm) hdC hdB
  have hAX : AllStd (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁]) :=
    allStd_append_of hA1 hlA ⟨hstdX1, hstdX2, trivial⟩
  have hrunAX : run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁]) =
      move (move (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA)) (tA v₁) (tC v₁))
        (tC v₁) (tB v₁) := by
    rw [run_append, hlA]; rfl
  have hlAX : lastTile (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁]) = tB v₁ := by
    rw [lastTile_append]; rfl
  -- the B-round
  have hbX := hbX1.move (tC v₁) (tB v₁)
  rw [← hrunAX] at hbX
  have hBwit : ∀ e ∈ pairs v₁ (rest ++ [v₁]),
      (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) (tB e.1)).testBit
        (featE G e.1 e.2) = true ∧
      (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) (tB e.2)).testBit
        (featE G e.1 e.2) = true := by
    intro e he
    have hae := hadj e he
    have key : ∀ u, (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁]))
        (tB u)).testBit (featE G e.1 e.2) = (tile (boardI G) (tB u)).testBit (featE G e.1 e.2) := by
      intro u
      rw [hrunAX, move_keeps_edge hbX1 hv₁ (Or.inl rfl),
        tile_move_of_ne (tA_ne_tB _ _).symm (tB_ne_tC _ _), hA3 _ _ (by unfold tB; omega)]
    rw [key, key]
    exact ⟨has_featE_B1 G hG hae, has_featE_B2 G hG hae⟩
  have hnoA : ∀ e ∈ pairs v₁ (rest ++ [v₁]),
      (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) (tA e.1)).testBit
        (featE G e.1 e.2) = false ∧
      (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) (tA e.2)).testBit
        (featE G e.1 e.2) = false := by
    intro e he
    rw [hrunAX]
    exact ⟨false_of_move (false_of_move (hA2 e he).1), false_of_move (false_of_move (hA2 e he).2)⟩
  have hint : ∀ w ∈ rest ++ [v₁], w ∉ [v₁] →
      Intact (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) w := by
    intro w hw hw1
    have hwn := hwsn w hw
    have hwv : w ≠ v₁ := by simpa using hw1
    refine (intact_boardI G hwn).of_eq (fun t f hf => ?_)
    have hf' : f < 3 * G.n := by have := featD_lt hwn; unfold featD at this; omega
    rw [hrunAX, move_keeps_other hbX1 hf' (by rw [tC_div, hf]; exact hwv),
      move_keeps_other hbA hf' (by rw [tA_div, hf]; exact hwv), hA4 _ _ hf']
  obtain ⟨hB1, hB2⟩ := bRoundStd hG (rest ++ [v₁]) [v₁] v₁ _ hbX hadj hnd hBwit hnoA hint
  have hAXB := allStd_append_of hAX hlAX hB1
  -- the last move B_v₁ → A_v₁
  have haX : ∀ t, (tile (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁])) t).testBit
      (featA v₁) = (tile (boardI G) t).testBit (featA v₁) := by
    intro t
    rw [hrunAX]
    rw [testBit_move_of_not_both, testBit_move_of_not_both, hA4 _ _ (featA_lt hv₁)]
    · rintro ⟨-, k2⟩
      rcases (has_featA G hv₁).mp (hbA _ _ k2) with h | h
      · exact tA_ne_tC _ _ h.symm
      · exact tB_ne_tC _ _ h.symm
    · rintro ⟨k1, -⟩
      rcases (has_featA G hv₁).mp (hbX1 _ _ k1) with h | h
      · exact tA_ne_tC _ _ h.symm
      · exact tB_ne_tC _ _ h.symm
  have hrunAXB : run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++
      bRound (rest ++ [v₁]) [v₁]) = run (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++
        [tC v₁, tB v₁])) (tB v₁) (bRound (rest ++ [v₁]) [v₁]) := by
    rw [run_append, hlAX]
  have hlAXB : lastTile (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++
      bRound (rest ++ [v₁]) [v₁]) = tB v₁ := by
    rw [lastTile_append, hlAX, bRound_last, hlast]
  have haB := hB2 v₁ (by simp) hv₁ (tB v₁)
  have haA := hB2 v₁ (by simp) hv₁ (tA v₁)
  rw [haX] at haB haA
  rw [← hrunAXB] at haB haA
  refine allStd_append_of hAXB hlAXB ⟨standard_of_witness (fun h => tA_ne_tB _ _ h.symm)
    (by rw [haB]; exact (has_featA G hv₁).mpr (Or.inr rfl))
    (by rw [haA]; exact (has_featA G hv₁).mpr (Or.inl rfl)), trivial⟩

/-! ## The play empties the board -/

/-- The moves of the B-round go between the B-tiles of the two ends of a trail edge, or stay
inside one vertex. -/
theorem bRound_pairs_cases : ∀ (ws seen : List ℕ) (prev : ℕ),
    ∀ e ∈ pairs (tB prev) (bRound ws seen),
      e.1 / 3 = e.2 / 3 ∨ ∃ ab ∈ pairs prev ws, e.1 = tB ab.1 ∧ e.2 = tB ab.2
  | [], _, _, e, he => by simp [bRound, pairs] at he
  | w :: ws, seen, prev, e, he => by
    rw [bRound] at he
    split_ifs at he
    · simp only [pairs, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inr ⟨(prev, w), by simp [pairs], rfl, rfl⟩
      · rcases bRound_pairs_cases ws seen w e he with h | ⟨ab, hab, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ab, List.mem_cons_of_mem _ hab, h⟩
    · simp only [List.cons_append, List.nil_append, pairs, List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | he
      · exact Or.inr ⟨(prev, w), by simp [pairs], rfl, rfl⟩
      · exact Or.inl (by simp only [tB_div, tC_div])
      · exact Or.inl (by simp only [tC_div, tA_div])
      · exact Or.inl (by simp only [tA_div, tB_div])
      · rcases bRound_pairs_cases ws (w :: seen) w e he with h | ⟨ab, hab, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ab, List.mem_cons_of_mem _ hab, h⟩

/-- The B-round moves between the B-tiles of the two ends of every trail edge. -/
theorem bRound_pairs_B : ∀ (ws seen : List ℕ) (prev : ℕ), ∀ ab ∈ pairs prev ws,
    (tB ab.1, tB ab.2) ∈ pairs (tB prev) (bRound ws seen)
  | [], _, _, ab, hab => by simp [pairs] at hab
  | w :: ws, seen, prev, ab, hab => by
    simp only [pairs, List.mem_cons] at hab
    rw [bRound]
    split_ifs
    · simp only [pairs, List.mem_cons]
      rcases hab with rfl | hab
      · exact Or.inl rfl
      · exact Or.inr (bRound_pairs_B ws seen w ab hab)
    · simp only [List.cons_append, List.nil_append, pairs, List.mem_cons]
      rcases hab with rfl | hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (bRound_pairs_B ws (w :: seen) w ab hab))))

/-- The B-round makes the detour `B_u → C_u → A_u → B_u` at every vertex `u` not seen before. -/
theorem bRound_pairs_detour : ∀ (ws seen : List ℕ) (prev u : ℕ), u ∈ ws → u ∉ seen →
    (tB u, tC u) ∈ pairs (tB prev) (bRound ws seen) ∧
    (tC u, tA u) ∈ pairs (tB prev) (bRound ws seen) ∧
    (tA u, tB u) ∈ pairs (tB prev) (bRound ws seen)
  | [], _, _, _, hu, _ => by simp at hu
  | w :: ws, seen, prev, u, hu, hus => by
    rw [bRound]
    split_ifs with hw
    · have hw' : w ∈ seen := by simpa using hw
      have hu' : u ∈ ws := by
        rcases List.mem_cons.mp hu with h | h
        · exact (hus (by rw [h]; exact hw')).elim
        · exact h
      obtain ⟨a, b, c⟩ := bRound_pairs_detour ws seen w u hu' hus
      simp only [pairs, List.mem_cons]
      exact ⟨Or.inr a, Or.inr b, Or.inr c⟩
    · simp only [List.cons_append, List.nil_append, pairs, List.mem_cons]
      by_cases huw : u = w
      · subst huw; simp
      · have hu' : u ∈ ws := by
          rcases List.mem_cons.mp hu with h | h
          · exact absurd h huw
          · exact h
        have hus' : u ∉ w :: seen := by simp [huw, hus]
        obtain ⟨a, b, c⟩ := bRound_pairs_detour ws (w :: seen) w u hu' hus'
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr a))), Or.inr (Or.inr (Or.inr (Or.inr b))),
          Or.inr (Or.inr (Or.inr (Or.inr c)))⟩

/-- **The play empties the board**, given only these facts about its moves `PA ++ PR`: every move
joins two different tiles; the moves of `PA` are between A-tiles; a move between tiles of two
different vertices joins the A-tiles or the B-tiles of the ends of a trail edge (a pair in
`TE`); the A-tiles of the ends of every trail edge are joined in `PA`, their B-tiles in `PR`;
and for every vertex `u`, any two of `A_u`, `B_u`, `C_u` are joined by some move. -/
theorem cleared_of_pairs (hG : G.Simple) (PA PR TE : List (ℕ × ℕ))
    (hne : ∀ e ∈ PA ++ PR, e.1 ≠ e.2)
    (hPA : ∀ e ∈ PA, e.1 % 3 = 0 ∧ e.2 % 3 = 0)
    (hcases : ∀ e ∈ PA ++ PR, e.1 / 3 = e.2 / 3 ∨
      ∃ ab ∈ TE, (e.1 = tA ab.1 ∧ e.2 = tA ab.2) ∨ (e.1 = tB ab.1 ∧ e.2 = tB ab.2))
    (hAA : ∀ ab ∈ TE, (tA ab.1, tA ab.2) ∈ PA)
    (hBB : ∀ ab ∈ TE, (tB ab.1, tB ab.2) ∈ PR)
    (hvert : ∀ u, u < G.n →
      (∃ e ∈ PA ++ PR, s(e.1, e.2) = s(tA u, tB u)) ∧
      (∃ e ∈ PA ++ PR, s(e.1, e.2) = s(tA u, tC u)) ∧
      (∃ e ∈ PA ++ PR, s(e.1, e.2) = s(tB u, tC u))) (f t : ℕ) :
    evolve (fun u => (tile (boardI G) u).testBit f) (PA ++ PR) t = false := by
  by_cases hex : ∃ t₀, (tile (boardI G) t₀).testBit f = true
  swap
  · have h0 : (fun u => (tile (boardI G) u).testBit f) = fun _ => false := by
      funext u
      cases h : (tile (boardI G) u).testBit f
      · rfl
      · exact absurd ⟨u, h⟩ hex
    rw [h0, evolve_false]
  obtain ⟨t₀, ht₀⟩ := hex
  obtain ⟨ht₀n, hc⟩ := feat_cases G ht₀
  rcases hc with ⟨hf3, hf⟩ | ⟨w, hw, hadj, hfw⟩
  · -- a feature of the vertex `t₀ / 3`: it is on exactly two tiles of that vertex
    have hu : t₀ / 3 < G.n := by omega
    obtain ⟨hAB, hAC, hBC⟩ := hvert (t₀ / 3) hu
    have hcase : f = featA (t₀ / 3) ∨ f = featC (t₀ / 3) ∨ f = featD (t₀ / 3) := by
      unfold featA featC featD; omega
    rcases hcase with rfl | rfl | rfl
    · exact evolve_pair _ _ (fun _ => has_featA G hu) (tA_ne_tB _ _) hne hAB t
    · exact evolve_pair _ _ (fun _ => has_featC G hu) (tA_ne_tC _ _) hne hAC t
    · exact evolve_pair _ _ (fun _ => has_featD G hu) (tB_ne_tC _ _) hne hBC t
  · -- the feature of the edge `vw`, `v = t₀ / 3`: it is on `A_v`, `B_v`, `A_w`, `B_w`
    subst hfw
    generalize hv' : t₀ / 3 = v at hadj ⊢
    have hv : v < G.n := by omega
    have hvw : v ≠ w := by
      rintro rfl; rw [hG.irrefl] at hadj; exact Bool.false_ne_true hadj
    have hhold : ∀ u, (tile (boardI G) u).testBit (featE G v w) = true ↔
        u = tA v ∨ u = tB v ∨ u = tA w ∨ u = tB w := fun u => has_featE G hG hadj
    by_cases htr : ∃ ab ∈ TE, s(ab.1, ab.2) = s(v, w)
    · -- a trail edge: the A-round deletes it from `A_v`, `A_w`, the B-round from `B_v`, `B_w`
      obtain ⟨ab, hab, habvw⟩ := htr
      let hA : ℕ → Bool := fun u => decide (u = tA v ∨ u = tA w)
      let hB : ℕ → Bool := fun u => decide (u = tB v ∨ u = tB w)
      have hsplit : (fun u => (tile (boardI G) u).testBit (featE G v w)) =
          fun u => hA u || hB u := by
        funext u
        rw [Bool.eq_iff_iff, hhold]
        simp only [hA, hB, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      have hAeq : ∀ u, evolve hA PA u = false := by
        refine evolve_pair hA PA (fun u => by simp [hA]) (fun h => hvw (tA_inj h))
          (fun e he => hne e (List.mem_append_left _ he)) ⟨(tA ab.1, tA ab.2), hAA ab hab, ?_⟩
        rcases Sym2.eq_iff.mp habvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2]
        · simp only [h1, h2, Sym2.eq_swap]
      have hnoB : ∀ e ∈ PA, hB e.1 = false ∧ hB e.2 = false := by
        intro e he
        obtain ⟨m1, m2⟩ := hPA e he
        simp only [hB, decide_eq_false_iff_not, not_or]
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
        · rw [h] at m1; unfold tB at m1; omega
        · rw [h] at m1; unfold tB at m1; omega
        · rw [h] at m2; unfold tB at m2; omega
        · rw [h] at m2; unfold tB at m2; omega
      have hBeq : evolve hB PA = hB := by
        apply evolve_frame
        rintro e he ⟨h1, -⟩
        rw [(hnoB e he).1] at h1
        exact Bool.false_ne_true h1
      have hPAeq : evolve (fun u => hA u || hB u) PA = hB := by
        funext u
        rw [evolve_or hA hB PA ?_ ?_ u, hAeq u, hBeq]
        · rfl
        · intro x ⟨h1, h2⟩
          simp only [hA, hB, decide_eq_true_eq] at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> (unfold tA tB at h; omega)
        · intro e he
          refine ⟨fun ⟨_, h2⟩ => ?_, fun ⟨h1, _⟩ => ?_⟩
          · rw [(hnoB e he).2] at h2; exact Bool.false_ne_true h2
          · rw [(hnoB e he).1] at h1; exact Bool.false_ne_true h1
      rw [hsplit, evolve_append, hPAeq]
      refine evolve_pair hB PR (fun u => by simp [hB]) (fun h => hvw (tB_inj h))
        (fun e he => hne e (List.mem_append_right _ he)) ⟨(tB ab.1, tB ab.2), hBB ab hab, ?_⟩ t
      rcases Sym2.eq_iff.mp habvw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2]
      · simp only [h1, h2, Sym2.eq_swap]
    · -- not a trail edge: no move joins a tile of `v` to a tile of `w`
      let h₁ : ℕ → Bool := fun u => decide (u = tA v ∨ u = tB v)
      let h₂ : ℕ → Bool := fun u => decide (u = tA w ∨ u = tB w)
      have k₁ : ∀ x, h₁ x = true → x / 3 = v := by
        intro x hx
        simp only [h₁, decide_eq_true_eq] at hx
        rcases hx with rfl | rfl
        · exact tA_div v
        · exact tB_div v
      have k₂ : ∀ x, h₂ x = true → x / 3 = w := by
        intro x hx
        simp only [h₂, decide_eq_true_eq] at hx
        rcases hx with rfl | rfl
        · exact tA_div w
        · exact tB_div w
      have hsplit : (fun u => (tile (boardI G) u).testBit (featE G v w)) =
          fun u => h₁ u || h₂ u := by
        funext u
        rw [Bool.eq_iff_iff, hhold]
        simp only [h₁, h₂, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      have hcross : ∀ e ∈ PA ++ PR, ∀ a b, e.1 / 3 = a → e.2 / 3 = b → s(a, b) = s(v, w) →
          False := by
        intro e he a b h1 h2 hab
        rcases hcases e he with h | ⟨ab, hab', h⟩
        · rcases Sym2.eq_iff.mp hab with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · exact hvw (a1.symm.trans (h1.symm.trans (h.trans (h2.trans a2))))
          · exact hvw (a2.symm.trans (h2.symm.trans (h.symm.trans (h1.trans a1))))
        · apply htr
          refine ⟨ab, hab', ?_⟩
          rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩
          · rw [a1, tA_div] at h1; rw [a2, tA_div] at h2; rw [h1, h2]; exact hab
          · rw [a1, tB_div] at h1; rw [a2, tB_div] at h2; rw [h1, h2]; exact hab
      rw [hsplit, evolve_or h₁ h₂ _ ?_ ?_ t,
        evolve_pair h₁ _ (fun u => by simp [h₁]) (tA_ne_tB _ _) hne (hvert v hv).1 t,
        evolve_pair h₂ _ (fun u => by simp [h₂]) (tA_ne_tB _ _) hne (hvert w hw).1 t]
      · rfl
      · intro x ⟨h1, h2⟩
        exact hvw ((k₁ x h1).symm.trans (k₂ x h2))
      · intro e he
        exact ⟨fun ⟨h1, h2⟩ => hcross e he v w (k₁ _ h1) (k₂ _ h2) rfl,
          fun ⟨h1, h2⟩ => hcross e he w v (k₂ _ h1) (k₁ _ h2) Sym2.eq_swap⟩

end Play

/-- **Theorem 3, "if", for every graph.** Let `v₁, rest…, v₁` be a closed trail of the simple
graph `G` (consecutive vertices adjacent) that uses no edge twice and passes through every
vertex. Then the play `playI (v₁ :: rest)` of Section 6.2 — A-round, crossing, B-round with
detours, last move — is a teleport-free play on `I(G)` that empties the board. -/
theorem ifTrail (G : Graph) (hG : G.Simple) (v₁ : ℕ) (rest : List ℕ)
    (hadj : ∀ e ∈ pairs v₁ (rest ++ [v₁]), G.adj e.1 e.2 = true)
    (hnd : (edges v₁ (rest ++ [v₁])).Nodup)
    (hspan : ∀ u, u < G.n → u ∈ v₁ :: rest) :
    ∃ b', Plays (boardI G) (playI (v₁ :: rest)).1 (playI (v₁ :: rest)).2 b' ∧ Cleared b' := by
  have hstd := play_std hG v₁ rest hadj hnd
  refine ⟨_, plays_run _ _ _ hstd, ?_⟩
  have hlast : lastTile v₁ (rest ++ [v₁]) = v₁ := by rw [lastTile_append]; rfl
  have l1 : lastTile (tA v₁) ((rest ++ [v₁]).map tA) = tA v₁ := by rw [lastTile_map, hlast]
  have l2 : lastTile (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁]) = tB v₁ := by
    rw [lastTile_append]; rfl
  have l3 : lastTile (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++
      bRound (rest ++ [v₁]) [v₁]) = tB v₁ := by
    rw [lastTile_append, l2, bRound_last, hlast]
  -- the moves of the play: the A-round, then the rest
  have hP : pairs (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++
        bRound (rest ++ [v₁]) [v₁] ++ [tA v₁]) =
      (pairs v₁ (rest ++ [v₁])).map (fun e => (tA e.1, tA e.2)) ++
        ([(tA v₁, tC v₁), (tC v₁, tB v₁)] ++ pairs (tB v₁) (bRound (rest ++ [v₁]) [v₁]) ++
          [(tB v₁, tA v₁)]) := by
    rw [pairs_append, l3, pairs_append, l2, pairs_append, l1, pairs_map]
    simp only [pairs, List.append_assoc, List.cons_append, List.nil_append]
  show Cleared (run (boardI G) (tA v₁) ((rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++
    bRound (rest ++ [v₁]) [v₁] ++ [tA v₁]))
  intro t
  apply Nat.eq_of_testBit_eq
  intro f
  rw [testBit_run, Nat.zero_testBit, hP]
  have memR : ∀ e, e ∈ pairs (tB v₁) (bRound (rest ++ [v₁]) [v₁]) →
      e ∈ (pairs v₁ (rest ++ [v₁])).map (fun e => (tA e.1, tA e.2)) ++
        ([(tA v₁, tC v₁), (tC v₁, tB v₁)] ++ pairs (tB v₁) (bRound (rest ++ [v₁]) [v₁]) ++
          [(tB v₁, tA v₁)]) :=
    fun e he => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ he))
  apply cleared_of_pairs hG _ _ (pairs v₁ (rest ++ [v₁]))
  · rw [← hP]; exact pairs_ne_of_allStd hstd
  · intro e he
    obtain ⟨ab, -, rfl⟩ := List.mem_map.mp he
    exact ⟨by unfold tA; omega, by unfold tA; omega⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp he
      exact Or.inr ⟨ab, hab, Or.inl ⟨rfl, rfl⟩⟩
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact Or.inl (by simp only [tA_div, tC_div])
        · exact Or.inl (by simp only [tC_div, tB_div])
      · rcases bRound_pairs_cases _ _ _ e he with h | ⟨ab, hab, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ab, hab, Or.inr h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rw [he]; exact Or.inl (by simp only [tB_div, tA_div])
  · intro ab hab
    exact List.mem_map_of_mem hab
  · intro ab hab
    exact List.mem_append_left _ (List.mem_append_right _ (bRound_pairs_B _ _ _ ab hab))
  · intro u hu
    by_cases huv : u = v₁
    · subst huv
      exact ⟨⟨(tB u, tA u), by simp, Sym2.eq_swap⟩, ⟨(tA u, tC u), by simp, rfl⟩,
        ⟨(tC u, tB u), by simp, Sym2.eq_swap⟩⟩
    · have hur : u ∈ rest := by
        rcases List.mem_cons.mp (hspan u hu) with h | h
        · exact absurd h huv
        · exact h
      obtain ⟨a, b, c⟩ := bRound_pairs_detour (rest ++ [v₁]) [v₁] v₁ u (by simp [hur])
        (by simp [huv])
      exact ⟨⟨(tA u, tB u), memR _ c, rfl⟩, ⟨(tC u, tA u), memR _ b, Sym2.eq_swap⟩,
        ⟨(tB u, tC u), memR _ a, rfl⟩⟩

/-- **Theorem 3, "if"**: a closed trail through every vertex that uses no edge twice makes
`I(G)` solvable without teleports. -/
theorem solvable_of_trail (G : Graph) (hG : G.Simple) (v₁ : ℕ) (rest : List ℕ)
    (hadj : ∀ e ∈ pairs v₁ (rest ++ [v₁]), G.adj e.1 e.2 = true)
    (hnd : (edges v₁ (rest ++ [v₁])).Nodup)
    (hspan : ∀ u, u < G.n → u ∈ v₁ :: rest) : Solvable (boardI G) := by
  obtain ⟨b', hp, hc⟩ := ifTrail G hG v₁ rest hadj hnd hspan
  exact ⟨_, _, b', hp, hc⟩

end TilesProof
