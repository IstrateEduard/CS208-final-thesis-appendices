import TilesProof.Facts

/-!
# The construction I(G) and machine-checked winning plays

`research/tiles/tiles_np_complete.md`, Section 5: every vertex `v` of a graph `G` gets three
tiles

    A_v = {a_v, c_v} ∪ {f_vw : w a neighbour of v}
    B_v = {a_v, d_v} ∪ {f_vw : w a neighbour of v}
    C_v = {c_v, d_v}

and Section 6.2 turns a closed trail through every vertex into a teleport-free play.
This file builds `I(G)` and that play in Lean, and has Lean's kernel check, move by move, that
the play is legal and clears the board, for several graphs.
-/

namespace TilesProof

/-- A graph on the vertices `0, …, n - 1`, given by a Boolean adjacency function. -/
structure Graph where
  n : ℕ
  adj : ℕ → ℕ → Bool

/-- The graph with the given list of edges. -/
def Graph.ofEdges (n : ℕ) (es : List (ℕ × ℕ)) : Graph :=
  ⟨n, fun u w => es.any fun e => (e.1 == u && e.2 == w) || (e.1 == w && e.2 == u)⟩

/-- The tile with exactly the one feature `f`. -/
def bit (f : ℕ) : ℕ := 2 ^ f

/-! ### Feature and tile numbers -/

/-- `a_v`, `c_v`, `d_v`. -/
def featA (v : ℕ) : ℕ := 3 * v
def featC (v : ℕ) : ℕ := 3 * v + 1
def featD (v : ℕ) : ℕ := 3 * v + 2
/-- `f_vw`, the same number for `vw` and `wv`, and different from all `a`, `c`, `d`. -/
def featE (G : Graph) (v w : ℕ) : ℕ := 3 * G.n + G.n * min v w + max v w

/-- `A_v`, `B_v`, `C_v`. -/
def tA (v : ℕ) : ℕ := 3 * v
def tB (v : ℕ) : ℕ := 3 * v + 1
def tC (v : ℕ) : ℕ := 3 * v + 2

/-- The features `f_vw` of all edges at `v`. -/
def edgeMask (G : Graph) (v : ℕ) : ℕ :=
  (List.range G.n).foldr (fun w acc => if G.adj v w then bit (featE G v w) ||| acc else acc) 0

def tileA (G : Graph) (v : ℕ) : ℕ := bit (featA v) ||| bit (featC v) ||| edgeMask G v
def tileB (G : Graph) (v : ℕ) : ℕ := bit (featA v) ||| bit (featD v) ||| edgeMask G v
def tileC (v : ℕ) : ℕ := bit (featC v) ||| bit (featD v)

/-- Tile number `i` of `I(G)`: `A_v`, `B_v`, `C_v` for `i = 3v, 3v + 1, 3v + 2`. -/
def tileI (G : Graph) (i : ℕ) : ℕ :=
  if i % 3 = 0 then tileA G (i / 3) else if i % 3 = 1 then tileB G (i / 3) else tileC (i / 3)

/-- The instance `I(G)`: `3n` tiles. -/
def boardI (G : Graph) : Board := (List.range (3 * G.n)).map (tileI G)

/-! ### The play of Section 6.2 -/

/-- The B-round with detours: visit `B_w` for each `w` in turn; at the first visit of a vertex
not yet `seen`, insert the detour `C_w, A_w, B_w`. -/
def bRound : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | w :: ws, seen =>
    if seen.contains w then tB w :: bRound ws seen
    else [tB w, tC w, tA w, tB w] ++ bRound ws (w :: seen)

/-- The play of Section 6.2 for the closed trail `v₁, v₂, …, v_k, v₁`
(given as the list `[v₁, …, v_k]`): the start tile and the list of moves.
A-round, crossing, B-round with detours, last move. -/
def playI : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | v₁ :: rest =>
    (tA v₁, (rest ++ [v₁]).map tA ++ [tC v₁, tB v₁] ++ bRound (rest ++ [v₁]) [v₁] ++ [tA v₁])

/-! ### A move-by-move checker, proved sound -/

/-- Replays a play: every move must be standard, and the board must be empty at the end. -/
def checkPlay : Board → ℕ → List ℕ → Bool
  | b, _, [] => b.all (· == 0)
  | b, x, y :: ys => (x != y && common b x y != 0) && checkPlay (move b x y) y ys

theorem cleared_of_all (b : Board) (h : b.all (· == 0) = true) : Cleared b := by
  induction b with
  | nil => intro i; simp
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    intro i
    cases i with
    | zero => simp [h.1]
    | succ i => rw [tile_cons_succ]; exact ih h.2 i

theorem checkPlay_sound : ∀ (b : Board) (x : ℕ) (ys : List ℕ),
    checkPlay b x ys = true → ∃ b', Plays b x ys b' ∧ Cleared b'
  | b, x, [], h => ⟨b, Plays.nil b x, cleared_of_all b h⟩
  | b, x, y :: ys, h => by
    simp only [checkPlay, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hxy, hc⟩, hrest⟩ := h
    obtain ⟨b', hp, hcl⟩ := checkPlay_sound (move b x y) y ys hrest
    exact ⟨b', Plays.cons ⟨hxy, hc⟩ hp, hcl⟩

theorem solvable_of_checkPlay {b : Board} {x : ℕ} {ys : List ℕ}
    (h : checkPlay b x ys = true) : Solvable b := by
  obtain ⟨b', hp, hc⟩ := checkPlay_sound b x ys h
  exact ⟨x, ys, b', hp, hc⟩

/-! ### Sharing number (computed) -/

/-- `atMost s c`: the number `c` has at most `s` binary ones (clears the lowest one `s` times). -/
def atMost : ℕ → ℕ → Bool
  | 0, c => c == 0
  | s + 1, c => c == 0 || atMost s (c &&& (c - 1))

/-- Any two different tiles share at most `s` features. -/
def sharingAtMost (b : Board) (s : ℕ) : Bool :=
  (List.range b.length).all fun i => (List.range b.length).all fun j =>
    i == j || atMost s (common b i j)

/-! ### Examples, checked by Lean's kernel -/

def triangle : Graph := .ofEdges 3 [(0, 1), (1, 2), (0, 2)]
def K4 : Graph := .ofEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
/-- The 3-dimensional cube: vertices are 3-bit numbers, edges join numbers that differ in
one bit. -/
def cube : Graph := .ofEdges 8
  [(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]
/-- Two triangles that share vertex 0: it has a closed trail through every vertex but no
Hamiltonian cycle (vertex 0 has degree 4). -/
def bowtie : Graph := .ofEdges 5 [(0, 1), (1, 2), (0, 2), (0, 3), (3, 4), (0, 4)]

/-- The worked example of Section 7 (15 moves). -/
theorem triangle_solvable : Solvable (boardI triangle) :=
  solvable_of_checkPlay (x := (playI [0, 1, 2]).1) (ys := (playI [0, 1, 2]).2)
    (by decide +kernel)

theorem K4_solvable : Solvable (boardI K4) :=
  solvable_of_checkPlay (x := (playI [0, 1, 2, 3]).1) (ys := (playI [0, 1, 2, 3]).2)
    (by decide +kernel)

/-- The cube, along the Hamiltonian cycle 0, 1, 3, 2, 6, 7, 5, 4 (a Gray code). -/
theorem cube_solvable : Solvable (boardI cube) :=
  solvable_of_checkPlay (x := (playI [0, 1, 3, 2, 6, 7, 5, 4]).1)
    (ys := (playI [0, 1, 3, 2, 6, 7, 5, 4]).2) (by decide +kernel)

/-- The bowtie, along the closed trail 0, 1, 2, 0, 3, 4, which passes vertex 0 twice. -/
theorem bowtie_solvable : Solvable (boardI bowtie) :=
  solvable_of_checkPlay (x := (playI [0, 1, 2, 0, 3, 4]).1)
    (ys := (playI [0, 1, 2, 0, 3, 4]).2) (by decide +kernel)

/-- For a cubic graph the sharing number of `I(G)` is at most 4 (`A_v`, `B_v` share `a_v` and
the three edge features). -/
theorem cube_sharing : sharingAtMost (boardI cube) 4 = true := by decide +kernel

/-- The paper's parity obstruction in action: a feature on three tiles. -/
theorem three_tiles_unsolvable : ¬ Solvable [1, 1, 1] := by
  intro h
  have := even_holders_of_solvable h 0
  revert this
  decide

end TilesProof
