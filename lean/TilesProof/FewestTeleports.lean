import TilesProof.Teleports
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Theorem 8 of the easy-cases note: the fewest teleports

`research/tiles/tiles_easy_cases.md`, Theorem 8: suppose any two tiles share at most one feature
and every feature is on an even number of tiles. Split the non-empty tiles into groups (linked
through shared features). A group with no tile carrying an odd number of features counts 1; a
group with `2m` such tiles counts `m`. If `N` is the total, the board can be cleared with `k`
teleports exactly when `N ≤ k + 1`; so the fewest teleports is `N - 1`.

* `need` is the number of groups without odd tiles plus half the number of odd tiles. Groups
  are counted by their first tile (`EvenRep`).
* Lower bound: one run of standard moves lowers `need` by at most 1 (`need_le_run`), and a play
  with `k` teleports is `k + 1` runs (`need_le_of_solvableWith`).
* Upper bound: a longest trail of the structure graph from a tile with an odd number of
  features (any non-empty tile if there is none) is a run that ends on a tile it empties and
  lowers `need` by 1 (`run_exists`); a teleport from the emptied tile starts the next run
  (`playsT_of_need`).
* `theorem8`, `theorem8_min`: the statement with `need`.
* `groupSum` is `N` exactly as the note writes it, a sum over the groups of `max(1, odd/2)`.
  Every group has an even number of odd tiles (`oddIn_even`), so `groupSum = need`
  (`groupSum_eq_need`), and `theorem8_groups`, `theorem8_groups_min` state Theorem 8 with it.
-/

namespace TilesProof

open Classical

/-! ## Groups and the bound -/

/-- Tiles `u` and `v` are in the same group: a chain of tiles links them, each sharing a
feature with the next. -/
def Conn (b : Board) (u v : ℕ) : Prop := Relation.ReflTransGen (Standard b) u v

/-- `t` is the first tile of a group in which every tile has an even number of features. -/
def EvenRep (b : Board) (t : ℕ) : Prop :=
  tile b t ≠ 0 ∧ (∀ u, u < t → ¬ Conn b u t) ∧ ∀ u, Conn b t u → (featSet b u).card % 2 = 0

/-- The number of groups in which every tile has an even number of features. -/
noncomputable def evenGroups (b : Board) : ℕ :=
  ((Finset.range b.length).filter (EvenRep b)).card

/-- The number `N` of Theorem 8: a group with no odd tile counts 1, a group with `2m` odd tiles
counts `m`. -/
noncomputable def need (b : Board) : ℕ := evenGroups b + oddTiles b / 2

theorem Conn.symm {b : Board} {u v : ℕ} (h : Conn b u v) : Conn b v u :=
  rtg_symm (fun _ _ h => Standard.symm' h) h

theorem Conn.trans {b : Board} {u v w : ℕ} (h1 : Conn b u v) (h2 : Conn b v w) : Conn b u w :=
  Relation.ReflTransGen.trans h1 h2

theorem need_cleared {b : Board} (hc : Cleared b) : need b = 0 := by
  have h1 : evenGroups b = 0 := by
    unfold evenGroups
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    exact ht.1 (hc t)
  have h2 : oddTiles b = 0 := by
    unfold oddTiles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    rw [featSet_cleared hc t, Finset.card_empty] at ht
    omega
  unfold need
  rw [h1, h2]

/-! ## What one run of standard moves changes -/

theorem lastTile_mem_cons (x : ℕ) (ys : List ℕ) : lastTile x ys ∈ x :: ys := by
  cases ys with
  | nil => simp [lastTile]
  | cons y l => exact List.mem_cons_of_mem _ (lastTile_mem x (List.cons_ne_nil y l))

theorem Plays.length_eq {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁) :
    B₁.length = B.length := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => rw [ih, length_move]

theorem Plays.share1 {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁) :
    Share1 B → Share1 B₁ := by
  induction hp with
  | nil => exact id
  | cons _ _ ih => exact fun h => ih (h.move _ _)

/-- Features are only deleted, so tiles that are linked later were linked from the start. -/
theorem Plays.standard_of {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    {u v : ℕ} (h : Standard B₁ u v) : Standard B u v :=
  ⟨h.1, fun h0 => h.2 (common_eq_zero_of_le (fun _ _ hz => hp.testBit_le hz) h0)⟩

theorem Plays.conn_of {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    {u v : ℕ} (h : Conn B₁ u v) : Conn B u v := by
  unfold Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hp.standard_of hs)

/-- Every tile a run visits is in the group of its first tile. -/
theorem Plays.conn_mem {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    {u : ℕ} (hu : u ∈ x :: ys) : Conn B x u :=
  reach_walk x ys hp.pairs_standard u hu

/-- A run does not touch the tiles outside the group of its first tile. -/
theorem Plays.tile_eq {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    {u : ℕ} (hu : ¬ Conn B x u) : tile B₁ u = tile B u := by
  by_contra h
  apply hu
  apply hp.conn_mem
  rcases hp.mem_of_ne h with rfl | h'
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ h'

/-- Under sharing number 1, a run changes the parity of the number of features only on its two
end tiles. -/
theorem Plays.card_parity {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    (hsh : Share1 B) {u : ℕ} (hx : u ≠ x) (hl : u ≠ lastTile x ys) :
    (featSet B u).card % 2 = (featSet B₁ u).card % 2 := by
  have h1 := hp.card_featSet1 hsh u
  have h2 := hp.degree_mod_two u
  rw [if_neg hx, if_neg hl] at h2
  omega

/-- **One run lowers the bound by at most 1.** -/
theorem need_le_run {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hsh : Share1 B)
    (hp : Plays B x ys B₁) : need B ≤ need B₁ + 1 := by
  have hlen := hp.length_eq
  have hxc : Conn B x x := Relation.ReflTransGen.refl
  have hec : Conn B x (lastTile x ys) := hp.conn_mem (lastTile_mem_cons x ys)
  -- the odd tiles of `B` are odd tiles of `B₁`, or one of the two ends of the run
  have hodd_sub : (Finset.range B.length).filter (fun t => (featSet B t).card % 2 = 1) ⊆
      (Finset.range B₁.length).filter (fun t => (featSet B₁ t).card % 2 = 1) ∪
        {x, lastTile x ys} := by
    intro t ht
    rw [Finset.mem_filter] at ht
    by_cases htx : t = x
    · simp [htx]
    by_cases hte : t = lastTile x ys
    · simp [hte]
    rw [Finset.mem_union, Finset.mem_filter, hlen]
    left
    have hpar := hp.card_parity hsh htx hte
    exact ⟨ht.1, by omega⟩
  -- even groups away from the run survive it
  have hEG : ∀ r, EvenRep B r → ¬ Conn B x r → EvenRep B₁ r := by
    intro r hr hxr
    refine ⟨?_, ?_, ?_⟩
    · rw [hp.tile_eq hxr]
      exact hr.1
    · intro u hu hc
      exact hr.2.1 u hu (hp.conn_of hc)
    · intro u hc
      have hBu : Conn B r u := hp.conn_of hc
      have hxu : ¬ Conn B x u := fun h => hxr (h.trans hBu.symm)
      have hfs : featSet B₁ u = featSet B u := by
        unfold featSet
        rw [hp.tile_eq hxu]
      rw [hfs]
      exact hr.2.2 u hBu
  by_cases hce : ∃ r, EvenRep B r ∧ Conn B x r
  · -- the run is inside an even group: that group may disappear, no odd tile is lost
    obtain ⟨r₀, hr₀, hxr₀⟩ := hce
    have hceven : ∀ u, Conn B x u → (featSet B u).card % 2 = 0 :=
      fun u hu => hr₀.2.2 u (hxr₀.symm.trans hu)
    have hsub : (Finset.range B.length).filter (EvenRep B) ⊆
        insert r₀ ((Finset.range B₁.length).filter (EvenRep B₁)) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      by_cases hxr : Conn B x r
      · have hrr : Conn B r r₀ := hxr.symm.trans hxr₀
        have : r = r₀ := by
          rcases lt_trichotomy r r₀ with h | h | h
          · exact absurd hrr (hr₀.2.1 r h)
          · exact h
          · exact absurd hrr.symm (hr.2.2.1 r₀ h)
        rw [this]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter, hlen]
        exact ⟨hr.1, hEG r hr.2 hxr⟩
    have h1 : evenGroups B ≤ evenGroups B₁ + 1 := by
      unfold evenGroups
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    have h2 : oddTiles B ≤ oddTiles B₁ := by
      unfold oddTiles
      apply Finset.card_le_card
      intro t ht
      rcases Finset.mem_union.mp (hodd_sub ht) with h | h
      · exact h
      · exfalso
        rw [Finset.mem_filter] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · have := hceven _ hxc
          omega
        · have := hceven _ hec
          omega
    unfold need
    omega
  · -- the run is inside a group with odd tiles: every even group survives
    push Not at hce
    have h1 : evenGroups B ≤ evenGroups B₁ := by
      unfold evenGroups
      apply Finset.card_le_card
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      rw [hlen]
      exact ⟨hr.1, hEG r hr.2 (hce r hr.2)⟩
    have h2 : oddTiles B ≤ oddTiles B₁ + 2 := by
      unfold oddTiles
      have h3 := Finset.card_le_card hodd_sub
      have h4 := Finset.card_union_le
        ((Finset.range B₁.length).filter (fun t => (featSet B₁ t).card % 2 = 1))
        {x, lastTile x ys}
      have h5 : ({x, lastTile x ys} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    unfold need
    omega

/-! ## The lower bound -/

/-- Cut a play at its first teleport: a run of standard moves, then (if there are teleports)
a teleport and the rest of the play. -/
theorem PlaysT.split {B : Board} {x k : ℕ} {B' : Board} (h : PlaysT B x k B') :
    ∃ ys B₁, Plays B x ys B₁ ∧ ((k = 0 ∧ B₁ = B') ∨ ∃ k' y, k = k' + 1 ∧ PlaysT B₁ y k' B') := by
  induction h with
  | nil B x => exact ⟨[], B, Plays.nil B x, Or.inl ⟨rfl, rfl⟩⟩
  | @std B x y k B' hs _ ih =>
    obtain ⟨ys, B₁, hp, hrest⟩ := ih
    exact ⟨y :: ys, B₁, Plays.cons hs hp, hrest⟩
  | @tele B x y k B' _ _ _ h' _ =>
    exact ⟨[], B, Plays.nil B x, Or.inr ⟨k, y, rfl, h'⟩⟩

theorem need_le_of_playsT (k : ℕ) : ∀ {B : Board} {x : ℕ} {B' : Board}, Share1 B →
    PlaysT B x k B' → Cleared B' → need B ≤ k + 1 := by
  induction k with
  | zero =>
    intro B x B' hsh h hc
    obtain ⟨ys, B₁, hp, hrest⟩ := h.split
    rcases hrest with ⟨_, rfl⟩ | ⟨k', y, hk, _⟩
    · have := need_le_run hsh hp
      rw [need_cleared hc] at this
      omega
    · omega
  | succ k ih =>
    intro B x B' hsh h hc
    obtain ⟨ys, B₁, hp, hrest⟩ := h.split
    rcases hrest with ⟨hk, _⟩ | ⟨k', y, hk, h'⟩
    · omega
    · have hk' : k' = k := by omega
      subst hk'
      have h1 := ih (hp.share1 hsh) h' hc
      have h2 := need_le_run hsh hp
      omega

/-- **Theorem 8, lower bound.** Under sharing number 1, clearing the board with at most `k`
teleports needs `need ≤ k + 1`. -/
theorem need_le_of_solvableWith {b : Board} (hsh : Share1 b) {k : ℕ} (h : SolvableWith b k) :
    need b ≤ k + 1 := by
  obtain ⟨x, j, b', hj, hp, hc⟩ := h
  have := need_le_of_playsT j hsh hp hc
  omega


/-! ## The upper bound: one run can lower the bound by 1

The run is a longest trail of the structure graph from a tile with an odd number of features
(any non-empty tile if there is none). It ends on a tile that it empties. If some group left
behind in the group of its first tile had no odd tile, an Eulerian circuit of it could be
spliced into the trail, making it longer. -/

section Longest

variable {n : ℕ} {H : ℕ → ℕ → Prop}

/-- A longest trail from `S`. -/
theorem exists_longest (hirr : ∀ u, ¬ H u u) (hlt : ∀ u w, H u w → u < n ∧ w < n) (S : ℕ) :
    ∃ ys, (∀ e ∈ pairs S ys, H e.1 e.2) ∧ (edges S ys).Nodup ∧
      ∀ zs, (∀ e ∈ pairs S zs, H e.1 e.2) → (edges S zs).Nodup → zs.length ≤ ys.length := by
  let P : ℕ → Prop := fun m =>
    ∃ zs, (∀ e ∈ pairs S zs, H e.1 e.2) ∧ (edges S zs).Nodup ∧ zs.length = m
  have hP0 : P 0 := ⟨[], by simp [pairs], by simp [edges], rfl⟩
  obtain ⟨ys, hadj, hnd, hlen⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (n.choose 2)) hP0
  refine ⟨ys, hadj, hnd, fun zs hz hznd => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (trail_length_le hirr hlt hz hznd) ⟨zs, hz, hznd, rfl⟩

/-- Splicing a closed trail into a trail at a common vertex. -/
theorem splice_into {x : ℕ} {ys : List ℕ} (hTadj : ∀ e ∈ pairs x ys, H e.1 e.2)
    (hTnd : (edges x ys).Nodup) {u : ℕ} (hu : u ∈ x :: ys)
    {cs : List ℕ} (hadj : ∀ e ∈ pairs u cs, H e.1 e.2) (hnd : (edges u cs).Nodup)
    (hdisj : ∀ e ∈ edges u cs, e ∉ edges x ys) (hc : lastTile u cs = u) :
    ∃ ys', ys'.length = ys.length + cs.length ∧ (∀ e ∈ pairs x ys', H e.1 e.2) ∧
      (edges x ys').Nodup := by
  obtain ⟨l₁, l₂, rfl, hl₁⟩ : ∃ l₁ l₂, ys = l₁ ++ l₂ ∧ lastTile x l₁ = u := by
    rw [List.mem_cons] at hu
    rcases hu with hu | hu
    · exact ⟨[], ys, rfl, hu.symm⟩
    · obtain ⟨s, t, hst⟩ := List.append_of_mem hu
      exact ⟨s ++ [u], t, by rw [hst]; simp, by rw [lastTile_append]; rfl⟩
  refine ⟨l₁ ++ (cs ++ l₂), by simp only [List.length_append]; omega, ?_, ?_⟩
  · intro e he
    rw [pairs_append, hl₁, pairs_append, hc, List.mem_append, List.mem_append] at he
    rcases he with he | he | he
    · exact hTadj e (by rw [pairs_append, List.mem_append]; exact Or.inl he)
    · exact hadj e he
    · exact hTadj e (by rw [pairs_append, hl₁, List.mem_append]; exact Or.inr he)
  · rw [edges_append, hl₁, edges_append, hc]
    rw [edges_append, hl₁] at hTnd hdisj
    have hperm : (edges x l₁ ++ (edges u cs ++ edges u l₂)).Perm
        (edges u cs ++ (edges x l₁ ++ edges u l₂)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    rw [hperm.nodup_iff, List.nodup_append]
    exact ⟨hnd, hTnd, fun a ha b hb hab => hdisj a ha (by rw [hab]; exact hb)⟩

end Longest

/-- The edges of `H` in the connected component of `w`. -/
def Comp (H : ℕ → ℕ → Prop) (w u v : ℕ) : Prop := H u v ∧ Relation.ReflTransGen H w u

theorem featSet_eq_empty {b : Board} {t : ℕ} (h : tile b t = 0) : featSet b t = ∅ := by
  simp [featSet, h]

/-- Linked tiles are linked in the structure graph. -/
theorem conn_tf {b : Board} {u v : ℕ} (h : Conn b u v) : Relation.ReflTransGen (TF b) u v := by
  unfold Conn at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a c _ hac ih =>
    obtain ⟨f, hfa, hfc⟩ := shared_feature hac.2
    exact (ih.tail (TF_tile b hfa)).tail (TF_tile' b hfc)

/-- A path of the structure graph from a tile reaches only tiles of its group, and features of
tiles of its group. -/
theorem tf_conn {b : Board} {r : ℕ} (hr : r < b.length) {v : ℕ}
    (h : Relation.ReflTransGen (TF b) r v) :
    (v < b.length → Conn b r v) ∧ (b.length ≤ v → ∃ t, Conn b r t ∧ TF b t v) := by
  induction h with
  | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd hr (by omega)⟩
  | @tail u v _ huv ih =>
    constructor
    · intro hv
      have hu : b.length ≤ u := by
        unfold TF at huv
        rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
      obtain ⟨t, hrt, htu⟩ := ih.2 hu
      by_cases htv : t = v
      · rw [← htv]
        exact hrt
      · have hbt : (tile b t).testBit (u - b.length) = true := by
          unfold TF at htu
          rcases htu with ⟨_, _, h⟩ | ⟨h1, _, _⟩
          · exact h
          · omega
        have hbv : (tile b v).testBit (u - b.length) = true := by
          unfold TF at huv
          rcases huv with ⟨_, h2, _⟩ | ⟨_, _, h⟩
          · omega
          · exact h
        have hstd : Standard b t v := ⟨htv, fun h0 => by
          have hc : (common b t v).testBit (u - b.length) = true := by
            rw [common, Nat.testBit_land, hbt, hbv]
            rfl
          rw [h0, Nat.zero_testBit] at hc
          exact Bool.false_ne_true hc⟩
        exact Relation.ReflTransGen.tail hrt hstd
    · intro hv
      have hu : u < b.length := by
        unfold TF at huv
        rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
      exact ⟨u, ih.1 hu, huv⟩

/-- A trail of the structure graph from a tile to a tile, and the same trail read as a play
(its tiles only), end at the same tile. -/
theorem lastTile_evens {b : Board} : ∀ (x : ℕ) (ys : List ℕ), x < b.length →
    (∀ e ∈ pairs x ys, TF b e.1 e.2) → lastTile x ys < b.length →
    lastTile x (evens ys) = lastTile x ys
  | x, [], _, _, _ => rfl
  | x, [a], hx, hadj, hl => by
    exfalso
    have h : TF b x a := hadj (x, a) (by simp [pairs])
    simp only [lastTile] at hl
    unfold TF at h
    rcases h with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  | x, a :: e :: rest, hx, hadj, hl => by
    have hxa : TF b x a := hadj (x, a) (by simp [pairs])
    have hae : TF b a e := hadj (a, e) (by simp [pairs])
    have ha : b.length ≤ a := by
      unfold TF at hxa
      rcases hxa with ⟨_, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    have he : e < b.length := by
      unfold TF at hae
      rcases hae with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
    simp only [evens, lastTile] at hl ⊢
    exact lastTile_evens e rest he (fun p hp => hadj p (by simp [pairs, hp])) hl

/-- A run leaves the groups away from its first tile as they were. -/
theorem Plays.conn_away {B : Board} {S : ℕ} {zs : List ℕ} {B₁ : Board} (hp : Plays B S zs B₁)
    {r u : ℕ} (hS : ¬ Conn B S r) (h : Conn B r u) : Conn B₁ r u := by
  have key : ∀ v, Conn B r v → ¬ Conn B S v := fun v hv hSv => hS (hSv.trans hv.symm)
  unfold Conn at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v w hrv hvw ih =>
    have hv := key v hrv
    have hw := key w (Relation.ReflTransGen.tail hrv hvw)
    refine Relation.ReflTransGen.tail ih ⟨hvw.1, ?_⟩
    show tile B₁ v &&& tile B₁ w ≠ 0
    rw [hp.tile_eq hv, hp.tile_eq hw]
    exact hvw.2

/-- An even group after a run, away from the run, was an even group before it. -/
theorem evenRep_back {B : Board} {S : ℕ} {zs : List ℕ} {B₁ : Board} (hp : Plays B S zs B₁)
    {r : ℕ} (hr : EvenRep B₁ r) (hS : ¬ Conn B S r) : EvenRep B r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hp.tile_eq hS]
    exact hr.1
  · intro u hu hc
    exact hr.2.1 u hu (hp.conn_away hS hc.symm).symm
  · intro u hc
    have hSu : ¬ Conn B S u := fun h => hS (h.trans hc.symm)
    have hfs : featSet B₁ u = featSet B u := by
      unfold featSet
      rw [hp.tile_eq hSu]
    rw [← hfs]
    exact hr.2.2 u (hp.conn_away hS hc)

/-- **No even group is left behind** by a longest trail: an Eulerian circuit of it could be
spliced in. Here `B₁` is the board once the edges of the trail are deleted. -/
theorem no_even_left {B : Board} {S : ℕ} {ys : List ℕ}
    (hadj : ∀ e ∈ pairs S ys, TF B e.1 e.2) (hnd : (edges S ys).Nodup)
    (hmax : ∀ zs, (∀ e ∈ pairs S zs, TF B e.1 e.2) → (edges S zs).Nodup →
      zs.length ≤ ys.length)
    {B₁ : Board} (hlen : B₁.length = B.length)
    (hinv : ∀ t f, (tile B₁ t).testBit f =
      ((tile B t).testBit f && !decide (s(t, B.length + f) ∈ edges S ys)))
    (heven₁ : ∀ f, holders B₁ f % 2 = 0) {r : ℕ} (hr : EvenRep B₁ r) (hSr : Conn B S r) :
    False := by
  -- the structure graph of `B₁` is that of `B` without the edges of the trail
  have hR1 : ∀ u v, TF B₁ u v → TF B u v ∧ s(u, v) ∉ edges S ys := by
    intro u v h
    unfold TF at h
    rw [hlen] at h
    rcases h with ⟨hu, hv, hb⟩ | ⟨hv, hu, hb⟩
    · rw [hinv, Bool.and_eq_true] at hb
      have hv' : B.length + (v - B.length) = v := by omega
      rw [hv'] at hb
      have h2 : s(u, v) ∉ edges S ys := by simpa using hb.2
      exact ⟨Or.inl ⟨hu, hv, hb.1⟩, h2⟩
    · rw [hinv, Bool.and_eq_true] at hb
      have hu' : B.length + (u - B.length) = u := by omega
      rw [hu'] at hb
      have h2 : s(v, u) ∉ edges S ys := by simpa using hb.2
      rw [Sym2.eq_swap] at h2
      exact ⟨Or.inr ⟨hv, hu, hb.1⟩, h2⟩
  have hR2 : ∀ u v, TF B u v → s(u, v) ∉ edges S ys → TF B₁ u v := by
    intro u v h hne
    unfold TF at h ⊢
    rw [hlen]
    rcases h with ⟨hu, hv, hb⟩ | ⟨hv, hu, hb⟩
    · left
      refine ⟨hu, hv, ?_⟩
      have hv' : B.length + (v - B.length) = v := by omega
      rw [hinv, hb, hv']
      simpa using hne
    · right
      refine ⟨hv, hu, ?_⟩
      have hu' : B.length + (u - B.length) = u := by omega
      rw [hinv, hb, hu', Sym2.eq_swap]
      simpa using hne
  -- the group of `r` after the run meets the trail
  have hpath : ∀ v, Relation.ReflTransGen (TF B) S v →
      ∃ w ∈ S :: ys, Relation.ReflTransGen (TF B₁) w v := by
    intro v h
    induction h with
    | refl => exact ⟨S, List.mem_cons_self, Relation.ReflTransGen.refl⟩
    | @tail u v _ huv ih =>
      obtain ⟨w, hw, hwu⟩ := ih
      by_cases he : s(u, v) ∈ edges S ys
      · exact ⟨v, mem_of_mem_edges he v (Sym2.mem_mk_right u v), Relation.ReflTransGen.refl⟩
      · exact ⟨w, hw, Relation.ReflTransGen.tail hwu (hR2 u v huv he)⟩
  obtain ⟨w, hw, hwr⟩ := hpath r (conn_tf hSr)
  have hrN : r < B₁.length := lt_length_of_ne_zero' hr.1
  -- every vertex of that component has even degree
  have hsymm₂ : ∀ u v, Comp (TF B₁) w u v → Comp (TF B₁) w v u :=
    fun u v h => ⟨TF_symm B₁ u v h.1, Relation.ReflTransGen.tail h.2 h.1⟩
  have hirr₂ : ∀ u, ¬ Comp (TF B₁) w u u := fun u h => TF_irr B₁ u h.1
  have hlt₂ : ∀ u v, Comp (TF B₁) w u v →
      u < B₁.length + B₁.sum ∧ v < B₁.length + B₁.sum := fun u v h => TF_lt B₁ u v h.1
  have hdeg : ∀ X,
      ((Finset.range (B₁.length + B₁.sum)).filter (Comp (TF B₁) w X)).card % 2 = 0 := by
    intro X
    by_cases hX : Relation.ReflTransGen (TF B₁) w X
    · have hfil : (Finset.range (B₁.length + B₁.sum)).filter (Comp (TF B₁) w X) =
          (Finset.range (B₁.length + B₁.sum)).filter (TF B₁ X) :=
        Finset.filter_congr (fun v _ => ⟨fun h => h.1, fun h => ⟨h, hX⟩⟩)
      rw [hfil]
      by_cases hXN : X < B₁.length
      · rw [TF_deg_tile B₁ hXN]
        have hrX : Relation.ReflTransGen (TF B₁) r X :=
          (rtg_symm (TF_symm B₁) hwr).trans hX
        exact hr.2.2 X ((tf_conn hrN hrX).1 hXN)
      · obtain ⟨f, rfl⟩ : ∃ f, X = B₁.length + f := ⟨X - B₁.length, by omega⟩
        rw [TF_deg_feat B₁ f]
        exact heven₁ f
    · have hfil : (Finset.range (B₁.length + B₁.sum)).filter (Comp (TF B₁) w X) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v _ h
        exact hX h.2
      rw [hfil]
      rfl
  -- and `w` has an edge in it
  have hwedge : ∃ v, Comp (TF B₁) w w v := by
    rcases Relation.ReflTransGen.cases_head hwr with h | ⟨c, hwc, _⟩
    · rw [← h] at hr
      obtain ⟨f, hf⟩ := Nat.exists_testBit_of_ne_zero hr.1
      exact ⟨B₁.length + f, TF_tile B₁ hf, Relation.ReflTransGen.refl⟩
    · exact ⟨c, hwc, Relation.ReflTransGen.refl⟩
  -- so the component has a closed trail through `w` with at least one edge
  obtain ⟨x, cs, hadj₂, hnd₂, hends, hsat⟩ := exists_euler_trail hsymm₂ hirr₂ hlt₂ w (by
    have hfil : (Finset.range (B₁.length + B₁.sum)).filter (fun X =>
        ((Finset.range (B₁.length + B₁.sum)).filter (Comp (TF B₁) w X)).card % 2 = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro X _ h
      have := hdeg X
      omega
    rw [hfil, Finset.card_empty]
    omega)
  obtain ⟨hxw, hcl⟩ : x = w ∧ lastTile x cs = w := by
    rcases hends with h | ⟨_, hodd, _, _⟩
    · exact h
    · have := hdeg x
      omega
  subst hxw
  obtain ⟨v, hwv⟩ := hwedge
  have hcs : cs.length ≠ 0 := by
    intro h0
    have := hsat _ List.mem_cons_self v hwv
    rw [List.eq_nil_of_length_eq_zero h0] at this
    simp [edges] at this
  -- splicing it into the trail gives a longer trail
  obtain ⟨zs, hzlen, hzadj, hznd⟩ := splice_into hadj hnd hw
    (fun e he => (hR1 _ _ (hadj₂ e he).1).1) hnd₂
    (fun e he => by
      obtain ⟨a, a', rfl, haa⟩ := trail_edge hadj₂ e he
      exact (hR1 a a' haa.1).2) hcl
  have := hmax zs hzadj hznd
  omega

/-- **One run that lowers the bound by 1 and ends on an emptied tile.** -/
theorem run_exists {B : Board} (hsh : Share1 B) (heven : ∀ f, holders B f % 2 = 0)
    (hnc : ¬ Cleared B) :
    ∃ x zs B₁, Plays B x zs B₁ ∧ tile B x ≠ 0 ∧ tile B₁ (lastTile x zs) = 0 ∧
      need B₁ + 1 ≤ need B := by
  -- the first tile: one with an odd number of features if there is one
  obtain ⟨S, hS0, hSodd⟩ : ∃ S, tile B S ≠ 0 ∧ (oddTiles B ≠ 0 → (featSet B S).card % 2 = 1) := by
    by_cases ho : oddTiles B = 0
    · unfold Cleared at hnc
      push Not at hnc
      obtain ⟨S, hS⟩ := hnc
      exact ⟨S, hS, fun h => absurd ho h⟩
    · obtain ⟨S, hS⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ho)
      rw [Finset.mem_filter] at hS
      refine ⟨S, fun h0 => ?_, fun _ => hS.2⟩
      have h2 := hS.2
      rw [featSet_eq_empty h0, Finset.card_empty] at h2
      omega
  have hSN : S < B.length := lt_length_of_ne_zero' hS0
  -- a longest trail of the structure graph from `S`
  obtain ⟨ys, hadj, hnd, hmax⟩ := exists_longest (TF_irr B) (TF_lt B) S
  -- it uses every edge at its end
  have hstuck : ∀ w, TF B (lastTile S ys) w → s(lastTile S ys, w) ∈ edges S ys := by
    intro w hw
    by_contra hne
    have h := hmax (ys ++ [w])
      (by
        intro p hp
        rw [pairs_append, List.mem_append] at hp
        rcases hp with hp | hp
        · exact hadj p hp
        · simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
          rw [hp]
          exact hw)
      (by
        rw [edges_append, List.nodup_append]
        refine ⟨hnd, by simp [edges], fun a ha c hc hac => ?_⟩
        simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at hc
        rw [hac, hc] at ha
        exact hne ha)
    simp at h
  -- so it ends on a tile
  have hdeg_end : ((Finset.range (B.length + B.sum)).filter (TF B (lastTile S ys))).card =
      (edges S ys).countP (fun e => decide (lastTile S ys ∈ e)) := by
    have h := card_nbrs_split (TF_symm B) (TF_lt B) (trail_edge hadj) (L₂ := [])
      (by simp) hnd List.nodup_nil (by simp) (z := lastTile S ys)
      (fun w hw => Or.inl (hstuck w hw))
    simpa using h
  have heN : lastTile S ys < B.length := by
    by_cases he : lastTile S ys = S
    · rw [he]
      exact hSN
    · have hpar := countP_edges_mod_two S ys (ne_of_adj (TF_irr B) hadj) (lastTile S ys)
      rw [if_neg he, if_pos rfl] at hpar
      have hys : ys ≠ [] := by
        rintro rfl
        exact he rfl
      have hlt : lastTile S ys < B.length + B.sum :=
        mem_lt_of_adj (TF_lt B) S ys hadj _ (lastTile_mem S hys)
      exact (TF_odd1 B heven hlt (by rw [hdeg_end]; omega)).1
  -- play it
  obtain ⟨B₁, hp, hinv⟩ := walk_plays1 B hsh ys B S [] hSN heN hadj
    (by rwa [List.nil_append]) (fun t f => by simp)
  have hinv' : ∀ t f, (tile B₁ t).testBit f =
      ((tile B t).testBit f && !decide (s(t, B.length + f) ∈ edges S ys)) := by
    intro t f
    rw [hinv, List.nil_append]
  have hlast : lastTile S (evens ys) = lastTile S ys := lastTile_evens S ys hSN hadj heN
  have he0 : tile B₁ (lastTile S ys) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro f
    rw [hinv', Nat.zero_testBit]
    cases hb : (tile B (lastTile S ys)).testBit f
    · rfl
    · simp [hstuck _ (TF_tile B hb)]
  refine ⟨S, evens ys, B₁, hp, hS0, by rw [hlast]; exact he0, ?_⟩
  -- the bound drops by 1
  have hlen := hp.length_eq
  have heven₁ : ∀ f, holders B₁ f % 2 = 0 := fun f => by
    rw [← hp.holders_mod_two f]
    exact heven f
  have hK : ∀ r, EvenRep B₁ r → ¬ Conn B S r := fun r hr hSr =>
    no_even_left hadj hnd hmax hlen hinv' heven₁ hr hSr
  have hback : ∀ r, EvenRep B₁ r → EvenRep B r := fun r hr => evenRep_back hp hr (hK r hr)
  have hcard := hp.card_featSet1 hsh
  have hdegp := hp.degree_mod_two
  have he0' : (featSet B₁ (lastTile S ys)).card = 0 := by
    rw [featSet_eq_empty he0, Finset.card_empty]
  by_cases ho : oddTiles B = 0
  · -- no tile has an odd number of features: the run is closed and its group disappears
    have hall : ∀ t, (featSet B t).card % 2 = 0 := by
      intro t
      by_cases ht : t < B.length
      · by_contra hodd
        have hmem : t ∈ (Finset.range B.length).filter (fun t => (featSet B t).card % 2 = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, by omega⟩
        unfold oddTiles at ho
        rw [Finset.card_eq_zero] at ho
        rw [ho] at hmem
        exact Finset.notMem_empty _ hmem
      · rw [featSet_eq_empty (tile_of_le B t (by omega)), Finset.card_empty]
    have heS : lastTile S ys = S := by
      by_contra hne
      have h1 := hcard (lastTile S ys)
      have h2 := hdegp (lastTile S ys)
      rw [hlast, if_neg hne, if_pos rfl] at h2
      have h3 := hall (lastTile S ys)
      omega
    have ho₁ : oddTiles B₁ = 0 := by
      unfold oddTiles
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ht
      have h1 := hcard t
      have h2 := hdegp t
      rw [hlast, heS] at h2
      have h3 := hall t
      split_ifs at h2 <;> omega
    -- the first tile of the group of `S`
    have hex : ∃ u, Conn B u S := ⟨S, Relation.ReflTransGen.refl⟩
    have hr₀ : EvenRep B (Nat.find hex) := by
      refine ⟨?_, ?_, fun u _ => hall u⟩
      · by_cases heq : Nat.find hex = S
        · rw [heq]
          exact hS0
        · rcases Relation.ReflTransGen.cases_head (Nat.find_spec hex) with h | ⟨c, hstd, _⟩
          · exact absurd h heq
          · exact ne_zero_of_standard hstd
      · intro u hu hc
        exact Nat.find_min hex hu (hc.trans (Nat.find_spec hex))
    have hSr₀ : Conn B S (Nat.find hex) := (Nat.find_spec hex).symm
    have hr₀mem : Nat.find hex ∈ (Finset.range B.length).filter (EvenRep B) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_length_of_ne_zero' hr₀.1), hr₀⟩
    have hsub : (Finset.range B₁.length).filter (EvenRep B₁) ⊆
        ((Finset.range B.length).filter (EvenRep B)).erase (Nat.find hex) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_erase, Finset.mem_filter, ← hlen]
      exact ⟨fun h => hK r hr.2 (h ▸ hSr₀), hr.1, hback r hr.2⟩
    have h1 : evenGroups B₁ + 1 ≤ evenGroups B := by
      unfold evenGroups
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hr₀mem] at h2
      have h3 : 0 < ((Finset.range B.length).filter (EvenRep B)).card :=
        Finset.card_pos.mpr ⟨_, hr₀mem⟩
      omega
    unfold need
    rw [ho, ho₁]
    omega
  · -- `S` has an odd number of features: the run ends on another such tile, and both become
    -- even
    have hSo := hSodd ho
    have heS : lastTile S ys ≠ S := by
      intro heq
      have h1 := hcard S
      have h2 := hdegp S
      rw [hlast, heq, if_pos rfl] at h2
      rw [heq] at he0'
      omega
    have hSo₁ : (featSet B₁ S).card % 2 = 0 := by
      have h1 := hcard S
      have h2 := hdegp S
      rw [hlast, if_pos rfl, if_neg (Ne.symm heS)] at h2
      omega
    have heo : (featSet B (lastTile S ys)).card % 2 = 1 := by
      have h1 := hcard (lastTile S ys)
      have h2 := hdegp (lastTile S ys)
      rw [hlast, if_neg heS, if_pos rfl] at h2
      omega
    have hsub : (Finset.range B₁.length).filter (fun t => (featSet B₁ t).card % 2 = 1) ⊆
        (Finset.range B.length).filter (fun t => (featSet B t).card % 2 = 1) \
          {S, lastTile S ys} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_sdiff, Finset.mem_filter, ← hlen]
      have htS : t ≠ S := fun h => by rw [h] at ht; omega
      have hte : t ≠ lastTile S ys := fun h => by rw [h, he0'] at ht; omega
      refine ⟨⟨ht.1, ?_⟩, by simp [htS, hte]⟩
      have h1 := hcard t
      have h2 := hdegp t
      rw [hlast, if_neg htS, if_neg hte] at h2
      omega
    have hpair : ({S, lastTile S ys} : Finset ℕ) ⊆
        (Finset.range B.length).filter (fun t => (featSet B t).card % 2 = 1) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hSN, hSo⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heN, heo⟩
    have h2 : oddTiles B₁ + 2 ≤ oddTiles B := by
      unfold oddTiles
      have h3 := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair (Ne.symm heS)] at h3
      have h4 := Finset.card_le_card hpair
      rw [Finset.card_pair (Ne.symm heS)] at h4
      omega
    have h1 : evenGroups B₁ ≤ evenGroups B := by
      unfold evenGroups
      apply Finset.card_le_card
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      rw [← hlen]
      exact ⟨hr.1, hback r hr.2⟩
    unfold need
    omega

/-! ## Theorem 8 -/

/-- A run of standard moves, then the rest of a play from where the run ends. -/
theorem Plays.thenT {B : Board} {x : ℕ} {ys : List ℕ} {B₁ : Board} (hp : Plays B x ys B₁)
    {k : ℕ} {B' : Board} (h : PlaysT B₁ (lastTile x ys) k B') : PlaysT B x k B' := by
  induction hp with
  | nil => exact h
  | cons hs _ ih => exact PlaysT.std hs (ih h)

theorem need_pos {B : Board} (hsh : Share1 B) (heven : ∀ f, holders B f % 2 = 0)
    (hnc : ¬ Cleared B) : 1 ≤ need B := by
  obtain ⟨_, _, _, _, _, _, h⟩ := run_exists hsh heven hnc
  omega

/-- **Theorem 8, upper bound.** A board with sharing number at most 1, every feature on an even
number of tiles and some feature left can be cleared, from a non-empty tile, with `need - 1`
teleports. -/
theorem playsT_of_need (m : ℕ) : ∀ {B : Board}, need B < m → Share1 B →
    (∀ f, holders B f % 2 = 0) → ¬ Cleared B →
    ∃ x k B', tile B x ≠ 0 ∧ PlaysT B x k B' ∧ Cleared B' ∧ k + 1 ≤ need B := by
  induction m with
  | zero => intro B h; omega
  | succ m ih =>
    intro B hm hsh heven hnc
    obtain ⟨x, zs, B₁, hp, hx0, he0, hneed⟩ := run_exists hsh heven hnc
    by_cases hc₁ : Cleared B₁
    · exact ⟨x, 0, B₁, hx0, hp.toT, hc₁, by omega⟩
    · have heven₁ : ∀ f, holders B₁ f % 2 = 0 := fun f => by
        rw [← hp.holders_mod_two f]
        exact heven f
      obtain ⟨x₁, k₁, B', hx₁, hp₁, hc', hk₁⟩ :=
        ih (by omega) (hp.share1 hsh) heven₁ hc₁
      have hne : lastTile x zs ≠ x₁ := fun h => hx₁ (by rw [← h]; exact he0)
      exact ⟨x, k₁ + 1, B', hx0, hp.thenT (PlaysT.tele hne (lt_length_of_ne_zero' hx₁)
        (common_eq_zero_of_tile he0 x₁) hp₁), hc', by omega⟩

/-- **Theorem 8 of the easy-cases note.** Suppose any two tiles share at most one feature and
every feature is on an even number of tiles. Then the board can be cleared with at most `k`
teleports exactly when `need ≤ k + 1`, where `need` counts 1 for every group of tiles with no
tile carrying an odd number of features and `m` for every group with `2m` such tiles. So the
fewest teleports is `need - 1`, and `0` when the board is already clear. -/
theorem theorem8 {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0) (k : ℕ) :
    SolvableWith b k ↔ need b ≤ k + 1 := by
  constructor
  · exact need_le_of_solvableWith hsh
  · intro hk
    by_cases hc : Cleared b
    · exact ⟨0, 0, b, Nat.zero_le k, PlaysT.nil b 0, hc⟩
    · obtain ⟨x, j, b', _, hp, hc', hj⟩ :=
        playsT_of_need (need b + 1) (Nat.lt_succ_self _) hsh heven hc
      exact ⟨x, j, b', by omega, hp, hc'⟩

/-- The fewest teleports, stated as a minimum: `need - 1` teleports suffice, and no fewer do. -/
theorem theorem8_min {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0) :
    SolvableWith b (need b - 1) ∧ ∀ k, SolvableWith b k → need b - 1 ≤ k := by
  refine ⟨(theorem8 hsh heven _).mpr (by omega), fun k h => ?_⟩
  have := (theorem8 hsh heven k).mp h
  omega

/-- Zero teleports: the board can be cleared without teleports exactly when `need ≤ 1`. -/
theorem solvable_iff_need {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0) :
    Solvable b ↔ need b ≤ 1 := by
  rw [solvable_iff_zero_teleports, theorem8 hsh heven 0]


/-! ## The bound as the note writes it: a sum over the groups

A group is given by its first tile (`IsRep`); `repOf` finds the first tile of the group of any
tile. A group counts `max(1, odd/2)`, where `odd` is its number of tiles with an odd number of
features (`oddIn`). -/

/-- `t` is the first tile of its group. -/
def IsRep (b : Board) (t : ℕ) : Prop := tile b t ≠ 0 ∧ ∀ u, u < t → ¬ Conn b u t

/-- The groups of the board, each given by its first tile. -/
noncomputable def reps (b : Board) : Finset ℕ := (Finset.range b.length).filter (IsRep b)

/-- The number of tiles with an odd number of features in the group of `t`. -/
noncomputable def oddIn (b : Board) (t : ℕ) : ℕ :=
  (((Finset.range b.length).filter (Conn b t)).filter
    (fun u => (featSet b u).card % 2 = 1)).card

/-- The number `N` of Theorem 8 as the note writes it: the sum over the groups of
`max(1, odd/2)`. -/
noncomputable def groupSum (b : Board) : ℕ := ∑ t ∈ reps b, max 1 (oddIn b t / 2)

/-- The first tile of the group of `u`. -/
noncomputable def repOf (b : Board) (u : ℕ) : ℕ :=
  Nat.find (⟨u, Relation.ReflTransGen.refl⟩ : ∃ v, Conn b v u)

theorem conn_repOf (b : Board) (u : ℕ) : Conn b (repOf b u) u := by
  unfold repOf
  exact Nat.find_spec (⟨u, Relation.ReflTransGen.refl⟩ : ∃ v, Conn b v u)

theorem repOf_le {b : Board} {u v : ℕ} (h : Conn b v u) : repOf b u ≤ v := by
  unfold repOf
  exact Nat.find_min' (⟨u, Relation.ReflTransGen.refl⟩ : ∃ v, Conn b v u) h

theorem isRep_repOf {b : Board} {u : ℕ} (hu : tile b u ≠ 0) : IsRep b (repOf b u) := by
  refine ⟨?_, fun v hv hc => ?_⟩
  · by_cases heq : repOf b u = u
    · rw [heq]
      exact hu
    · rcases Relation.ReflTransGen.cases_head (conn_repOf b u) with h | ⟨c, hstd, _⟩
      · exact absurd h heq
      · exact ne_zero_of_standard hstd
  · have := repOf_le (hc.trans (conn_repOf b u))
    omega

theorem repOf_eq {b : Board} {t u : ℕ} (ht : IsRep b t) (h : Conn b t u) : repOf b u = t := by
  have h1 := repOf_le h
  rcases Nat.lt_or_ge (repOf b u) t with hlt | hge
  · exact absurd ((conn_repOf b u).trans h.symm) (ht.2 _ hlt)
  · omega

theorem ne_zero_of_odd {b : Board} {u : ℕ} (h : (featSet b u).card % 2 = 1) :
    tile b u ≠ 0 := by
  intro h0
  rw [featSet_eq_empty h0, Finset.card_empty] at h
  omega

/-- Every odd tile is in exactly one group, so the odd tiles of the groups add up to all the odd
tiles. -/
theorem sum_oddIn (b : Board) : ∑ t ∈ reps b, oddIn b t = oddTiles b := by
  unfold oddTiles
  have hmaps : (((Finset.range b.length).filter (fun t => (featSet b t).card % 2 = 1) :
      Finset ℕ) : Set ℕ).MapsTo (repOf b) (reps b) := by
    intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu
    have hu0 := ne_zero_of_odd hu.2
    rw [Finset.mem_coe]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_length_of_ne_zero' (isRep_repOf hu0).1), isRep_repOf hu0⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro t ht
  have htr : IsRep b t := (Finset.mem_filter.mp ht).2
  unfold oddIn
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu, hc⟩, hodd⟩
    exact ⟨⟨hu, hodd⟩, repOf_eq htr hc⟩
  · rintro ⟨⟨hu, hodd⟩, hrep⟩
    refine ⟨⟨hu, ?_⟩, hodd⟩
    rw [← hrep]
    exact conn_repOf b u

theorem common_ne_zero_of_bits {b : Board} {u v f : ℕ} (hu : (tile b u).testBit f = true)
    (hv : (tile b v).testBit f = true) : common b u v ≠ 0 := by
  intro h0
  have hc : (common b u v).testBit f = true := by
    rw [common, Nat.testBit_land, hu, hv]
    rfl
  rw [h0, Nat.zero_testBit] at hc
  exact Bool.false_ne_true hc

theorem card_featSet_eq_sum (b : Board) (u : ℕ) :
    (featSet b u).card =
      ∑ f ∈ Finset.range b.sum, if (tile b u).testBit f = true then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext f
  rw [mem_featSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => ⟨feat_lt_sum h, h⟩, fun h => h.2⟩

/-- **Each group has an even number of odd tiles** when every feature is on an even number of
tiles. Count the pairs (tile, feature) inside a group both ways: a feature is on all of its
tiles or on none of them, since two tiles carrying it are linked. -/
theorem oddIn_even {b : Board} (heven : ∀ f, holders b f % 2 = 0) (t : ℕ) :
    oddIn b t % 2 = 0 := by
  have hsum :
      (∑ u ∈ (Finset.range b.length).filter (Conn b t), (featSet b u).card) % 2 = 0 := by
    rw [Finset.sum_congr rfl (fun u _ => card_featSet_eq_sum b u), Finset.sum_comm]
    apply Nat.mod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro f _
    rw [← Finset.card_filter]
    by_cases hex : ∃ u ∈ (Finset.range b.length).filter (Conn b t),
        (tile b u).testBit f = true
    · obtain ⟨u, hu, hbu⟩ := hex
      rw [Finset.mem_filter] at hu
      have hset : ((Finset.range b.length).filter (Conn b t)).filter
          (fun v => (tile b v).testBit f = true) =
          (Finset.range b.length).filter (fun v => (tile b v).testBit f = true) := by
        ext v
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hv, _⟩, hbv⟩
          exact ⟨hv, hbv⟩
        · rintro ⟨hv, hbv⟩
          refine ⟨⟨hv, ?_⟩, hbv⟩
          by_cases huv : u = v
          · rw [← huv]
            exact hu.2
          · exact Relation.ReflTransGen.tail hu.2 ⟨huv, common_ne_zero_of_bits hbu hbv⟩
      rw [hset]
      exact Nat.dvd_of_mod_eq_zero (heven f)
    · have hset : ((Finset.range b.length).filter (Conn b t)).filter
          (fun v => (tile b v).testBit f = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hbv
        exact hex ⟨v, hv, hbv⟩
      rw [hset, Finset.card_empty]
      exact dvd_zero 2
  rw [Finset.sum_nat_mod] at hsum
  have hmod : ∑ u ∈ (Finset.range b.length).filter (Conn b t), (featSet b u).card % 2 =
      oddIn b t := by
    unfold oddIn
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro u _
    rcases Nat.mod_two_eq_zero_or_one (featSet b u).card with h | h <;> simp [h]
  rw [hmod] at hsum
  exact hsum

/-- The groups without odd tiles are the even groups of `need`. -/
theorem evenGroups_eq (b : Board) :
    evenGroups b = ((reps b).filter (fun t => oddIn b t = 0)).card := by
  unfold evenGroups reps
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro t _
  unfold EvenRep IsRep oddIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨h0, hmin, hev⟩
    refine ⟨⟨h0, hmin⟩, fun u hu hodd => ?_⟩
    rw [Finset.mem_filter] at hu
    have := hev u hu.2
    omega
  · rintro ⟨⟨h0, hmin⟩, hno⟩
    refine ⟨h0, hmin, fun u hc => ?_⟩
    by_cases hu : u < b.length
    · by_contra hodd
      exact hno (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, hc⟩) (by omega)
    · rw [featSet_eq_empty (tile_of_le b u (by omega)), Finset.card_empty]

/-- **The note's sum over the groups is `need`**, when every feature is on an even number of
tiles. -/
theorem groupSum_eq_need {b : Board} (heven : ∀ f, holders b f % 2 = 0) :
    groupSum b = need b := by
  have hev := oddIn_even heven
  have hterm : ∀ t ∈ reps b, max 1 (oddIn b t / 2) =
      (if oddIn b t = 0 then 1 else 0) + oddIn b t / 2 := by
    intro t _
    have := hev t
    rw [max_def]
    split_ifs <;> omega
  have hhalf : ∑ t ∈ reps b, oddIn b t / 2 = oddTiles b / 2 := by
    have h2 : 2 * ∑ t ∈ reps b, oddIn b t / 2 = ∑ t ∈ reps b, oddIn b t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have := hev t
      omega
    rw [sum_oddIn] at h2
    omega
  unfold groupSum need
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.card_filter, hhalf,
    evenGroups_eq]

/-- **Theorem 8, with `N` written as in the note.** Suppose any two tiles share at most one
feature and every feature is on an even number of tiles. Then the board can be cleared with at
most `k` teleports exactly when `N ≤ k + 1`, where `N` is the sum over the groups of tiles of
`max(1, odd/2)` and `odd` is the number of tiles of the group with an odd number of
features. -/
theorem theorem8_groups {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0)
    (k : ℕ) : SolvableWith b k ↔ groupSum b ≤ k + 1 := by
  rw [groupSum_eq_need heven]
  exact theorem8 hsh heven k

/-- The fewest teleports is `N - 1`, with `N` written as in the note. -/
theorem theorem8_groups_min {b : Board} (hsh : Share1 b) (heven : ∀ f, holders b f % 2 = 0) :
    SolvableWith b (groupSum b - 1) ∧ ∀ k, SolvableWith b k → groupSum b - 1 ≤ k := by
  rw [groupSum_eq_need heven]
  exact theorem8_min hsh heven

end TilesProof
