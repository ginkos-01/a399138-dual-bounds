-- Pure-kernel formalization of the three-axis reduction theorems used by three_axis_ub.cpp
-- to prove a(13) ≤ 325.
-- ZERO `native_decide`, ZERO `sorry`, pure standard Lean 4 axioms only.

import A399138.Defs

namespace A399138

/-! ### Axis slices, full slices, and deficient slices -/

def sliceX (S : List Pt3) (x : Nat) : List Pt3 :=
  S.filter (fun p => p.x == x)

def sliceY (S : List Pt3) (y : Nat) : List Pt3 :=
  S.filter (fun p => p.y == y)

abbrev sliceZ (S : List Pt3) (z : Nat) : List Pt3 :=
  sliceAt S z

def fullX (n : Nat) (S : List Pt3) : List Nat :=
  (List.range n).filter (fun x => (sliceX S x).length == 2 * n)

def fullY (n : Nat) (S : List Pt3) : List Nat :=
  (List.range n).filter (fun y => (sliceY S y).length == 2 * n)

abbrev fullZ (n : Nat) (S : List Pt3) : List Nat :=
  fullHeights n S

def deficZ (n : Nat) (S : List Pt3) : List Nat :=
  (List.range n).filter (fun z => decide ((sliceAt S z).length ≤ 2 * n - 2))

/-! ### Full cube symmetry group B_3 (48 signed coordinate permutations) -/

inductive Perm3 where
  | p012 | p021 | p102 | p120 | p201 | p210
  deriving DecidableEq, Repr

structure B3Elem where
  perm : Perm3
  fx : Bool
  fy : Bool
  fz : Bool
  deriving DecidableEq, Repr

def permPt : Perm3 → Pt3 → Pt3
  | .p012, ⟨x, y, z⟩ => ⟨x, y, z⟩
  | .p021, ⟨x, y, z⟩ => ⟨x, z, y⟩
  | .p102, ⟨x, y, z⟩ => ⟨y, x, z⟩
  | .p120, ⟨x, y, z⟩ => ⟨y, z, x⟩
  | .p201, ⟨x, y, z⟩ => ⟨z, x, y⟩
  | .p210, ⟨x, y, z⟩ => ⟨z, y, x⟩

def reflect1 (n : Nat) (f : Bool) (c : Nat) : Nat :=
  if f then n - 1 - c else c

def reflect3 (n : Nat) (fx fy fz : Bool) (p : Pt3) : Pt3 :=
  ⟨reflect1 n fx p.x, reflect1 n fy p.y, reflect1 n fz p.z⟩

def applyB3Pt (n : Nat) (g : B3Elem) (p : Pt3) : Pt3 :=
  reflect3 n g.fx g.fy g.fz (permPt g.perm p)

def applyB3 (n : Nat) (g : B3Elem) (S : List Pt3) : List Pt3 :=
  S.map (applyB3Pt n g)

private theorem reflect1_lt {n c : Nat} (f : Bool) (hc : c < n) : reflect1 n f c < n := by
  cases f <;> simp only [reflect1, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem reflect1_inj {n a b : Nat} (f : Bool) (ha : a < n) (hb : b < n)
    (h : reflect1 n f a = reflect1 n f b) : a = b := by
  cases f <;> simp only [reflect1, Bool.false_eq_true, ↓reduceIte] at h <;> omega

private theorem reflect1_diff (n : Nat) (f : Bool) {a b : Nat} (ha : a < n) (hb : b < n) :
    ((reflect1 n f b : Int) - (reflect1 n f a : Int)) =
      if f then -((b : Int) - (a : Int)) else ((b : Int) - (a : Int)) := by
  cases f <;> simp only [reflect1, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem permPt_inGrid {n : Nat} (pm : Perm3) {p : Pt3} (hp : inGrid n p) :
    inGrid n (permPt pm p) := by
  cases p; cases pm <;> simp only [permPt, inGrid] at hp ⊢ <;> exact ⟨by omega, by omega, by omega⟩

private theorem permPt_inj (pm : Perm3) {p q : Pt3} (h : permPt pm p = permPt pm q) : p = q := by
  cases p; cases q; cases pm <;> simp_all [permPt]

private theorem applyB3Pt_inGrid {n : Nat} (g : B3Elem) {p : Pt3} (hp : inGrid n p) :
    inGrid n (applyB3Pt n g p) := by
  have h1 := permPt_inGrid g.perm hp
  exact ⟨reflect1_lt g.fx h1.1, reflect1_lt g.fy h1.2.1, reflect1_lt g.fz h1.2.2⟩

private theorem applyB3Pt_inj {n : Nat} (g : B3Elem) {p q : Pt3}
    (hp : inGrid n p) (hq : inGrid n q) (h : applyB3Pt n g p = applyB3Pt n g q) : p = q := by
  have hp' := permPt_inGrid g.perm hp
  have hq' := permPt_inGrid g.perm hq
  simp only [applyB3Pt, reflect3, Pt3.mk.injEq] at h
  have hx := reflect1_inj g.fx hp'.1 hq'.1 h.1
  have hy := reflect1_inj g.fy hp'.2.1 hq'.2.1 h.2.1
  have hz := reflect1_inj g.fz hp'.2.2 hq'.2.2 h.2.2
  have hpq : permPt g.perm p = permPt g.perm q := by
    cases hpp : permPt g.perm p; cases hqq : permPt g.perm q
    rw [hpp, hqq] at hx hy hz; simp_all
  exact permPt_inj g.perm hpq

private theorem reflect3_collinear_iff {n : Nat} (fx fy fz : Bool) {p1 p2 p3 : Pt3}
    (h1 : inGrid n p1) (h2 : inGrid n p2) (h3 : inGrid n p3) :
    collinear3 (reflect3 n fx fy fz p1) (reflect3 n fx fy fz p2) (reflect3 n fx fy fz p3) →
    collinear3 p1 p2 p3 := by
  intro hc
  simp only [collinear3, cross3, reflect3, Prod.mk.injEq] at hc ⊢
  rw [reflect1_diff n fx h1.1 h2.1, reflect1_diff n fy h1.2.1 h2.2.1, reflect1_diff n fz h1.2.2 h2.2.2,
      reflect1_diff n fx h1.1 h3.1, reflect1_diff n fy h1.2.1 h3.2.1, reflect1_diff n fz h1.2.2 h3.2.2] at hc
  cases fx <;> cases fy <;> cases fz <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc <;>
    exact ⟨by grind, by grind, by grind⟩

private theorem permPt_collinear (pm : Perm3) {p1 p2 p3 : Pt3} :
    collinear3 (permPt pm p1) (permPt pm p2) (permPt pm p3) → collinear3 p1 p2 p3 := by
  intro hc
  cases p1; cases p2; cases p3; cases pm <;>
    simp only [collinear3, cross3, permPt, Prod.mk.injEq] at hc ⊢ <;>
    exact ⟨by grind, by grind, by grind⟩

/-- **Theorem (B_3 Invariance).** Every cube symmetry `g ∈ B_3` preserves
`NoThreeInLine n S` and the cardinality `S.length`. -/
theorem b3_isometry_preserves_NoThreeInLine {n : Nat} (g : B3Elem) {S : List Pt3}
    (hS : NoThreeInLine n S) :
    NoThreeInLine n (applyB3 n g S) ∧ (applyB3 n g S).length = S.length := by
  refine ⟨⟨?_, ?_, ?_⟩, List.length_map _⟩
  · exact nodup_map_inj_on hS.1 (fun a ha b hb hab => applyB3Pt_inj g (hS.2.1 a ha) (hS.2.1 b hb) hab)
  · intro q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact applyB3Pt_inGrid g (hS.2.1 p hp)
  · intro q1 hq1 q2 hq2 q3 hq3 h12 h13 h23 hcol
    rcases List.mem_map.mp hq1 with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp hq2 with ⟨p2, hp2, rfl⟩
    rcases List.mem_map.mp hq3 with ⟨p3, hp3, rfl⟩
    have hp12 : p1 ≠ p2 := fun h => h12 (by subst h; rfl)
    have hp13 : p1 ≠ p3 := fun h => h13 (by subst h; rfl)
    have hp23 : p2 ≠ p3 := fun h => h23 (by subst h; rfl)
    have hperm_col := reflect3_collinear_iff g.fx g.fy g.fz
      (permPt_inGrid g.perm (hS.2.1 p1 hp1))
      (permPt_inGrid g.perm (hS.2.1 p2 hp2))
      (permPt_inGrid g.perm (hS.2.1 p3 hp3)) hcol
    exact hS.2.2 p1 hp1 p2 hp2 p3 hp3 hp12 hp13 hp23 (permPt_collinear g.perm hperm_col)

/-! ### Directional capacity bound and pigeonhole full slices -/

private theorem sum_indicator_eq_filter_length {α : Type} (L : List α) (p : α → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega

/-- **Theorem (Directional Capacity Bound).** For any valid `S ⊆ {0..n-1}^3` (`n ≥ 1`),
`|S| + |D_z(S)| ≤ n(2n - 1) + |F_z(S)|`, where `F_z` counts full (`2n`-point) slices and
`D_z` counts deficient (`≤ 2n - 2`-point) slices. -/
theorem directional_capacity_bound {n : Nat} {S : List Pt3}
    (hn : 1 ≤ n) (hS : NoThreeInLine n S) :
    S.length + (deficZ n S).length ≤ n * (2 * n - 1) + (fullZ n S).length := by
  have hsum := sum_filter_range S Pt3.z n (fun p hp => (hS.2.1 p hp).2.2)
  have hpt : ∀ z ∈ List.range n,
      (sliceAt S z).length + (if decide ((sliceAt S z).length ≤ 2 * n - 2) then 1 else 0) ≤
      (2 * n - 1) + (if (sliceAt S z).length == 2 * n then 1 else 0) := by
    intro z _
    have hle := slice_card_le_two_mul hS z
    by_cases hfull : (sliceAt S z).length = 2 * n
    · simp only [hfull, beq_self_eq_true, ↓reduceIte]
      have hnd : ¬ (2 * n ≤ 2 * n - 2) := by omega
      simp [hnd]; omega
    · have hbeq : ((sliceAt S z).length == 2 * n) = false := beq_eq_false_iff_ne.mpr hfull
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases hdef : (sliceAt S z).length ≤ 2 * n - 2
      · simp [hdef]; omega
      · simp [hdef]; omega
  have hsum_le :
      ((List.range n).map (fun z => (sliceAt S z).length + (if decide ((sliceAt S z).length ≤ 2 * n - 2) then 1 else 0))).sum ≤
      ((List.range n).map (fun z => (2 * n - 1) + (if (sliceAt S z).length == 2 * n then 1 else 0))).sum :=
    sum_map_le_sum_map (List.range n) _ _ hpt
  have hsum_add : ∀ (L : List Nat) (f g : Nat → Nat),
      (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
    intro L f g
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hsum_add, hsum_add] at hsum_le
  have hS_eq : ((List.range n).map (fun z => (sliceAt S z).length)).sum = S.length := hsum
  have hdef_eq : ((List.range n).map (fun z => if decide ((sliceAt S z).length ≤ 2 * n - 2) then 1 else 0)).sum =
      (deficZ n S).length := sum_indicator_eq_filter_length (List.range n) _
  have hfull_eq : ((List.range n).map (fun z => if (sliceAt S z).length == 2 * n then 1 else 0)).sum =
      (fullZ n S).length := sum_indicator_eq_filter_length (List.range n) _
  have hc_eq : ((List.range n).map (fun _ => 2 * n - 1)).sum = n * (2 * n - 1) := by
    rw [sum_const_mul, List.length_range]
  rw [hS_eq, hdef_eq, hc_eq, hfull_eq] at hsum_le
  exact hsum_le

/-- Corollary: if `|F_z(S)| < |D_z(S)| + target_excess`, then `|S| < n(2n - 1) + target_excess`. -/
theorem directional_reject_of_excess {n target_excess : Nat} {S : List Pt3}
    (hn : 1 ≤ n) (hS : NoThreeInLine n S)
    (hrej : (fullZ n S).length < (deficZ n S).length + target_excess) :
    S.length < n * (2 * n - 1) + target_excess := by
  have hcap := directional_capacity_bound hn hS
  omega

private theorem pos_n_of_gt {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S)
    (hgt : n * (2 * n - 1) < S.length) : 1 ≤ n := by
  by_cases hn : n = 0
  · subst hn
    cases S with
    | nil => simp at hgt
    | cons p _ => have := (hS.2.1 p (by simp)).1; omega
  · omega

private theorem filter_perm_len_eq {n : Nat} (g : B3Elem) {S : List Pt3}
    (_hS : NoThreeInLine n S)
    (sel : Pt3 → Nat) (target : Nat) (ht : target < n)
    (hsel_lt : ∀ p ∈ S, sel p < n)
    (hsel : ∀ p, (applyB3Pt n g p).z = reflect1 n g.fz (sel p)) :
    (sliceZ (applyB3 n g S) (reflect1 n g.fz target)).length =
    (S.filter (fun p => sel p == target)).length := by
  unfold sliceZ sliceAt applyB3
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply, hsel p]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => reflect1_inj g.fz (hsel_lt p hp) ht h, fun h => by rw [h]⟩

private theorem fullZ_pos_of_gt {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S)
    (hgt : n * (2 * n - 1) < S.length) : 0 < (fullZ n S).length := by
  have hn := pos_n_of_gt hS hgt
  have hcap := directional_capacity_bound hn hS
  omega

/-- **Theorem (Pigeonhole Full Slices on All Three Axes).**
Any valid `S ⊆ {0..n-1}^3` with `|S| > n(2n - 1)` contains at least one full `2n`-point
slice orthogonal to each coordinate axis (`x`, `y`, and `z`). -/
theorem exists_full_slices_of_gt_n_2n_minus_1 {n : Nat} {S : List Pt3}
    (hS : NoThreeInLine n S)
    (hgt : n * (2 * n - 1) < S.length) :
    0 < (fullX n S).length ∧ 0 < (fullY n S).length ∧ 0 < (fullZ n S).length := by
  have hz := fullZ_pos_of_gt hS hgt
  have hx : 0 < (fullX n S).length := by
    let g : B3Elem := ⟨.p210, false, false, false⟩
    have ⟨hS', hlen'⟩ := b3_isometry_preserves_NoThreeInLine g hS
    have hz' := fullZ_pos_of_gt hS' (by omega)
    rcases List.length_pos_iff_exists_mem.mp hz' with ⟨k, hk⟩
    have hk_r : k < n := List.mem_range.mp (List.mem_filter.mp hk).1
    have hk_l : (sliceZ (applyB3 n g S) k).length = 2 * n := beq_iff_eq.mp (List.mem_filter.mp hk).2
    have heq := filter_perm_len_eq g hS Pt3.x k hk_r (fun p hp => (hS.2.1 p hp).1) (fun p => by cases p; rfl)
    simp only [reflect1, g, Bool.false_eq_true, ↓reduceIte] at heq
    have hmem : k ∈ fullX n S := List.mem_filter.mpr ⟨List.mem_range.mpr hk_r,
      beq_iff_eq.mpr (by unfold sliceX; rw [← heq]; exact hk_l)⟩
    exact List.length_pos_of_mem hmem
  have hy : 0 < (fullY n S).length := by
    let g : B3Elem := ⟨.p021, false, false, false⟩
    have ⟨hS', hlen'⟩ := b3_isometry_preserves_NoThreeInLine g hS
    have hz' := fullZ_pos_of_gt hS' (by omega)
    rcases List.length_pos_iff_exists_mem.mp hz' with ⟨k, hk⟩
    have hk_r : k < n := List.mem_range.mp (List.mem_filter.mp hk).1
    have hk_l : (sliceZ (applyB3 n g S) k).length = 2 * n := beq_iff_eq.mp (List.mem_filter.mp hk).2
    have heq := filter_perm_len_eq g hS Pt3.y k hk_r (fun p hp => (hS.2.1 p hp).2.1) (fun p => by cases p; rfl)
    simp only [reflect1, g, Bool.false_eq_true, ↓reduceIte] at heq
    have hmem : k ∈ fullY n S := List.mem_filter.mpr ⟨List.mem_range.mpr hk_r,
      beq_iff_eq.mpr (by unfold sliceY; rw [← heq]; exact hk_l)⟩
    exact List.length_pos_of_mem hmem
  exact ⟨hx, hy, hz⟩

/-! ### Exact B_3 centrality reduction -/

private def centerScore (n k : Nat) : Nat :=
  Nat.min k (n - 1 - k)

private theorem centerScore_reflect (n : Nat) (f : Bool) {k : Nat} (hk : k < n) :
    centerScore n (reflect1 n f k) = centerScore n k := by
  unfold centerScore reflect1
  cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_def] <;>
    split <;> split <;> omega

private theorem exists_max_score {n : Nat} {L : List Nat} (hne : 0 < L.length) :
    ∃ m ∈ L, ∀ x ∈ L, centerScore n x ≤ centerScore n m := by
  induction L with
  | nil => simp at hne
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact Nat.le_refl _⟩
    | cons b bs =>
      rcases ih (by simp) with ⟨m, hm, hmax⟩
      by_cases h : centerScore n a ≤ centerScore n m
      · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h
        · exact hmax x hx'
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_refl _
        · have := hmax x hx'; omega

private theorem slice_len_reflect3_x {n : Nat} (fx fy fz : Bool) {S : List Pt3}
    (hS : NoThreeInLine n S) {x : Nat} (hx : x < n) :
    (sliceX (applyB3 n ⟨.p012, fx, fy, fz⟩ S) (reflect1 n fx x)).length = (sliceX S x).length := by
  unfold sliceX applyB3
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp_in := hS.2.1 p hp
  simp only [Function.comp_apply, applyB3Pt, permPt, reflect3]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => reflect1_inj fx hp_in.1 hx h, fun h => by rw [h]⟩

private theorem slice_len_reflect3_y {n : Nat} (fx fy fz : Bool) {S : List Pt3}
    (hS : NoThreeInLine n S) {y : Nat} (hy : y < n) :
    (sliceY (applyB3 n ⟨.p012, fx, fy, fz⟩ S) (reflect1 n fy y)).length = (sliceY S y).length := by
  unfold sliceY applyB3
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp_in := hS.2.1 p hp
  simp only [Function.comp_apply, applyB3Pt, permPt, reflect3]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => reflect1_inj fy hp_in.2.1 hy h, fun h => by rw [h]⟩

private theorem slice_len_reflect3_z {n : Nat} (fx fy fz : Bool) {S : List Pt3}
    (hS : NoThreeInLine n S) {z : Nat} (hz : z < n) :
    (sliceZ (applyB3 n ⟨.p012, fx, fy, fz⟩ S) (reflect1 n fz z)).length = (sliceZ S z).length := by
  unfold sliceZ sliceAt applyB3
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p hp
  have hp_in := hS.2.1 p hp
  simp only [Function.comp_apply, applyB3Pt, permPt, reflect3]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => reflect1_inj fz hp_in.2.2 hz h, fun h => by rw [h]⟩

private theorem reflect1_invol {n k : Nat} (f : Bool) (hk : k < n) :
    reflect1 n f (reflect1 n f k) = k := by
  cases f <;> simp only [reflect1, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem perm_slice_len {n : Nat} (pm : Perm3) (S : List Pt3)
    (sel1 sel2 : Pt3 → Nat) (k : Nat)
    (h : ∀ p, sel1 (permPt pm p) = sel2 p) :
    ((applyB3 n ⟨pm, false, false, false⟩ S).filter (fun q => sel1 q == k)).length =
    (S.filter (fun p => sel2 p == k)).length := by
  unfold applyB3
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_apply, applyB3Pt, reflect3, reflect1, Bool.false_eq_true, ↓reduceIte, h p]

/-- **Theorem (B_3 Centrality Reduction).**
If `S ⊆ {0..n-1}^3` is valid and `|S| > n(2n - 1)`, then some `B_3`-equivalent set `S'`
has full slices at `0 ≤ x0 ≤ y0 ≤ z0 ≤ (n - 1) / 2` such that every slice strictly closer
to the center on each axis is non-full. -/
theorem centrality_reduction {n : Nat} {S : List Pt3}
    (hS : NoThreeInLine n S)
    (hgt : n * (2 * n - 1) < S.length) :
    ∃ S', NoThreeInLine n S' ∧ S'.length = S.length ∧
      ∃ x0 y0 z0, x0 ≤ y0 ∧ y0 ≤ z0 ∧ z0 ≤ (n - 1) / 2 ∧
        x0 ∈ fullX n S' ∧ y0 ∈ fullY n S' ∧ z0 ∈ fullZ n S' ∧
        (∀ x, x0 < x → x < n - 1 - x0 → x ∉ fullX n S') ∧
        (∀ y, y0 < y → y < n - 1 - y0 → y ∉ fullY n S') ∧
        (∀ z, z0 < z → z < n - 1 - z0 → z ∉ fullZ n S') := by
  have ⟨hx_pos, hy_pos, hz_pos⟩ := exists_full_slices_of_gt_n_2n_minus_1 hS hgt
  rcases exists_max_score (n := n) hx_pos with ⟨ax, hax_mem, hax_max⟩
  rcases exists_max_score (n := n) hy_pos with ⟨ay, hay_mem, hay_max⟩
  rcases exists_max_score (n := n) hz_pos with ⟨az, haz_mem, haz_max⟩
  have hax_lt : ax < n := List.mem_range.mp (List.mem_filter.mp hax_mem).1
  have hay_lt : ay < n := List.mem_range.mp (List.mem_filter.mp hay_mem).1
  have haz_lt : az < n := List.mem_range.mp (List.mem_filter.mp haz_mem).1
  let fx : Bool := decide (n - 1 - ax < ax)
  let fy : Bool := decide (n - 1 - ay < ay)
  let fz : Bool := decide (n - 1 - az < az)
  let gr : B3Elem := ⟨.p012, fx, fy, fz⟩
  let S1 := applyB3 n gr S
  have ⟨hS1, hlen1⟩ := b3_isometry_preserves_NoThreeInLine gr hS
  let bx := reflect1 n fx ax
  let by_ := reflect1 n fy ay
  let bz := reflect1 n fz az
  have hbx_le : bx ≤ (n - 1) / 2 := by
    simp only [bx, fx, reflect1]; by_cases h : n - 1 - ax < ax <;> simp [h] <;> omega
  have hby_le : by_ ≤ (n - 1) / 2 := by
    simp only [by_, fy, reflect1]; by_cases h : n - 1 - ay < ay <;> simp [h] <;> omega
  have hbz_le : bz ≤ (n - 1) / 2 := by
    simp only [bz, fz, reflect1]; by_cases h : n - 1 - az < az <;> simp [h] <;> omega
  have hbx_full : bx ∈ fullX n S1 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fx hax_lt), beq_iff_eq.mpr ?_⟩
    rw [slice_len_reflect3_x fx fy fz hS hax_lt]
    exact beq_iff_eq.mp (List.mem_filter.mp hax_mem).2
  have hby_full : by_ ∈ fullY n S1 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fy hay_lt), beq_iff_eq.mpr ?_⟩
    rw [slice_len_reflect3_y fx fy fz hS hay_lt]
    exact beq_iff_eq.mp (List.mem_filter.mp hay_mem).2
  have hbz_full : bz ∈ fullZ n S1 := by
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fz haz_lt), beq_iff_eq.mpr ?_⟩
    rw [slice_len_reflect3_z fx fy fz hS haz_lt]
    exact beq_iff_eq.mp (List.mem_filter.mp haz_mem).2
  have hsc_refl_eq : ∀ a : Nat, reflect1 n (decide (n - 1 - a < a)) a = centerScore n a := by
    intro a
    simp only [reflect1, centerScore, Nat.min_def]
    by_cases h : n - 1 - a < a <;> simp [h] <;> omega
  have hbx_no : ∀ x, bx < x → x < n - 1 - bx → x ∉ fullX n S1 := by
    intro x hlo hhi hmem
    have hx_lt : x < n := List.mem_range.mp (List.mem_filter.mp hmem).1
    have hpre_full : reflect1 n fx x ∈ fullX n S := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fx hx_lt), beq_iff_eq.mpr ?_⟩
      have hl := slice_len_reflect3_x fx fy fz hS (reflect1_lt fx hx_lt)
      rw [reflect1_invol fx hx_lt] at hl
      rw [← hl]; exact beq_iff_eq.mp (List.mem_filter.mp hmem).2
    have hsc := hax_max _ hpre_full
    rw [centerScore_reflect n fx hx_lt, ← hsc_refl_eq ax] at hsc
    change centerScore n x ≤ bx at hsc
    simp only [centerScore, Nat.min_def] at hsc
    split at hsc <;> omega
  have hby_no : ∀ y, by_ < y → y < n - 1 - by_ → y ∉ fullY n S1 := by
    intro y hlo hhi hmem
    have hy_lt : y < n := List.mem_range.mp (List.mem_filter.mp hmem).1
    have hpre_full : reflect1 n fy y ∈ fullY n S := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fy hy_lt), beq_iff_eq.mpr ?_⟩
      have hl := slice_len_reflect3_y fx fy fz hS (reflect1_lt fy hy_lt)
      rw [reflect1_invol fy hy_lt] at hl
      rw [← hl]; exact beq_iff_eq.mp (List.mem_filter.mp hmem).2
    have hsc := hay_max _ hpre_full
    rw [centerScore_reflect n fy hy_lt, ← hsc_refl_eq ay] at hsc
    change centerScore n y ≤ by_ at hsc
    simp only [centerScore, Nat.min_def] at hsc
    split at hsc <;> omega
  have hbz_no : ∀ z, bz < z → z < n - 1 - bz → z ∉ fullZ n S1 := by
    intro z hlo hhi hmem
    have hz_lt : z < n := List.mem_range.mp (List.mem_filter.mp hmem).1
    have hpre_full : reflect1 n fz z ∈ fullZ n S := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (reflect1_lt fz hz_lt), beq_iff_eq.mpr ?_⟩
      have hl := slice_len_reflect3_z fx fy fz hS (reflect1_lt fz hz_lt)
      rw [reflect1_invol fz hz_lt] at hl
      rw [← hl]; exact beq_iff_eq.mp (List.mem_filter.mp hmem).2
    have hsc := haz_max _ hpre_full
    rw [centerScore_reflect n fz hz_lt, ← hsc_refl_eq az] at hsc
    change centerScore n z ≤ bz at hsc
    simp only [centerScore, Nat.min_def] at hsc
    split at hsc <;> omega
  -- Sort (bx, by_, bz) via one of the 6 permutations in S_3
  have liftX : ∀ pm k, (∀ p, (permPt pm p).x = p.x) → (k ∈ fullX n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullX n S1) := by
    intro pm k h; unfold fullX; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceX _ k).length = (sliceX S1 k).length from perm_slice_len pm S1 Pt3.x Pt3.x k h]
  have liftY : ∀ pm k, (∀ p, (permPt pm p).y = p.y) → (k ∈ fullY n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullY n S1) := by
    intro pm k h; unfold fullY; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceY _ k).length = (sliceY S1 k).length from perm_slice_len pm S1 Pt3.y Pt3.y k h]
  have liftZ : ∀ pm k, (∀ p, (permPt pm p).z = p.z) → (k ∈ fullZ n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullZ n S1) := by
    intro pm k h; unfold fullZ fullHeights; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceAt _ k).length = (sliceAt S1 k).length from perm_slice_len pm S1 Pt3.z Pt3.z k h]
  have liftXY : ∀ pm k, (∀ p, (permPt pm p).x = p.y) → (k ∈ fullX n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullY n S1) := by
    intro pm k h; unfold fullX fullY; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceX _ k).length = (sliceY S1 k).length from perm_slice_len pm S1 Pt3.x Pt3.y k h]
  have liftXZ : ∀ pm k, (∀ p, (permPt pm p).x = p.z) → (k ∈ fullX n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullZ n S1) := by
    intro pm k h; unfold fullX fullZ fullHeights; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceX _ k).length = (sliceAt S1 k).length from perm_slice_len pm S1 Pt3.x Pt3.z k h]
  have liftYX : ∀ pm k, (∀ p, (permPt pm p).y = p.x) → (k ∈ fullY n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullX n S1) := by
    intro pm k h; unfold fullY fullX; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceY _ k).length = (sliceX S1 k).length from perm_slice_len pm S1 Pt3.y Pt3.x k h]
  have liftYZ : ∀ pm k, (∀ p, (permPt pm p).y = p.z) → (k ∈ fullY n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullZ n S1) := by
    intro pm k h; unfold fullY fullZ fullHeights; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceY _ k).length = (sliceAt S1 k).length from perm_slice_len pm S1 Pt3.y Pt3.z k h]
  have liftZX : ∀ pm k, (∀ p, (permPt pm p).z = p.x) → (k ∈ fullZ n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullX n S1) := by
    intro pm k h; unfold fullZ fullHeights fullX; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceAt _ k).length = (sliceX S1 k).length from perm_slice_len pm S1 Pt3.z Pt3.x k h]
  have liftZY : ∀ pm k, (∀ p, (permPt pm p).z = p.y) → (k ∈ fullZ n (applyB3 n ⟨pm, false, false, false⟩ S1) ↔ k ∈ fullY n S1) := by
    intro pm k h; unfold fullZ fullHeights fullY; simp only [List.mem_filter, beq_iff_eq]; rw [show (sliceAt _ k).length = (sliceY S1 k).length from perm_slice_len pm S1 Pt3.z Pt3.y k h]
  by_cases hxy : bx ≤ by_
  · by_cases hyz : by_ ≤ bz
    · -- bx ≤ by_ ≤ bz (p012)
      let gp : B3Elem := ⟨.p012, false, false, false⟩
      have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
      refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, bx, by_, bz, hxy, hyz, hbz_le,
        (liftX .p012 bx (fun p => by cases p; rfl)).mpr hbx_full,
        (liftY .p012 by_ (fun p => by cases p; rfl)).mpr hby_full,
        (liftZ .p012 bz (fun p => by cases p; rfl)).mpr hbz_full,
        fun x h1 h2 hm => hbx_no x h1 h2 ((liftX .p012 x (fun p => by cases p; rfl)).mp hm),
        fun y h1 h2 hm => hby_no y h1 h2 ((liftY .p012 y (fun p => by cases p; rfl)).mp hm),
        fun z h1 h2 hm => hbz_no z h1 h2 ((liftZ .p012 z (fun p => by cases p; rfl)).mp hm)⟩
    · by_cases hxz : bx ≤ bz
      · -- bx ≤ bz ≤ by_ (p021)
        let gp : B3Elem := ⟨.p021, false, false, false⟩
        have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
        refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, bx, bz, by_, hxz, by omega, hby_le,
          (liftX .p021 bx (fun p => by cases p; rfl)).mpr hbx_full,
          (liftYZ .p021 bz (fun p => by cases p; rfl)).mpr hbz_full,
          (liftZY .p021 by_ (fun p => by cases p; rfl)).mpr hby_full,
          fun x h1 h2 hm => hbx_no x h1 h2 ((liftX .p021 x (fun p => by cases p; rfl)).mp hm),
          fun y h1 h2 hm => hbz_no y h1 h2 ((liftYZ .p021 y (fun p => by cases p; rfl)).mp hm),
          fun z h1 h2 hm => hby_no z h1 h2 ((liftZY .p021 z (fun p => by cases p; rfl)).mp hm)⟩
      · -- bz ≤ bx ≤ by_ (p201)
        let gp : B3Elem := ⟨.p201, false, false, false⟩
        have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
        refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, bz, bx, by_, by omega, hxy, hby_le,
          (liftXZ .p201 bz (fun p => by cases p; rfl)).mpr hbz_full,
          (liftYX .p201 bx (fun p => by cases p; rfl)).mpr hbx_full,
          (liftZY .p201 by_ (fun p => by cases p; rfl)).mpr hby_full,
          fun x h1 h2 hm => hbz_no x h1 h2 ((liftXZ .p201 x (fun p => by cases p; rfl)).mp hm),
          fun y h1 h2 hm => hbx_no y h1 h2 ((liftYX .p201 y (fun p => by cases p; rfl)).mp hm),
          fun z h1 h2 hm => hby_no z h1 h2 ((liftZY .p201 z (fun p => by cases p; rfl)).mp hm)⟩
  · by_cases hxz : bx ≤ bz
    · -- by_ ≤ bx ≤ bz (p102)
      let gp : B3Elem := ⟨.p102, false, false, false⟩
      have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
      refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, by_, bx, bz, by omega, hxz, hbz_le,
        (liftXY .p102 by_ (fun p => by cases p; rfl)).mpr hby_full,
        (liftYX .p102 bx (fun p => by cases p; rfl)).mpr hbx_full,
        (liftZ .p102 bz (fun p => by cases p; rfl)).mpr hbz_full,
        fun x h1 h2 hm => hby_no x h1 h2 ((liftXY .p102 x (fun p => by cases p; rfl)).mp hm),
        fun y h1 h2 hm => hbx_no y h1 h2 ((liftYX .p102 y (fun p => by cases p; rfl)).mp hm),
        fun z h1 h2 hm => hbz_no z h1 h2 ((liftZ .p102 z (fun p => by cases p; rfl)).mp hm)⟩
    · by_cases hyz : by_ ≤ bz
      · -- by_ ≤ bz ≤ bx (p120)
        let gp : B3Elem := ⟨.p120, false, false, false⟩
        have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
        refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, by_, bz, bx, hyz, by omega, hbx_le,
          (liftXY .p120 by_ (fun p => by cases p; rfl)).mpr hby_full,
          (liftYZ .p120 bz (fun p => by cases p; rfl)).mpr hbz_full,
          (liftZX .p120 bx (fun p => by cases p; rfl)).mpr hbx_full,
          fun x h1 h2 hm => hby_no x h1 h2 ((liftXY .p120 x (fun p => by cases p; rfl)).mp hm),
          fun y h1 h2 hm => hbz_no y h1 h2 ((liftYZ .p120 y (fun p => by cases p; rfl)).mp hm),
          fun z h1 h2 hm => hbx_no z h1 h2 ((liftZX .p120 z (fun p => by cases p; rfl)).mp hm)⟩
      · -- bz ≤ by_ ≤ bx (p210)
        let gp : B3Elem := ⟨.p210, false, false, false⟩
        have ⟨hS2, hlen2⟩ := b3_isometry_preserves_NoThreeInLine gp hS1
        refine ⟨applyB3 n gp S1, hS2, hlen2.trans hlen1, bz, by_, bx, by omega, by omega, hbx_le,
          (liftXZ .p210 bz (fun p => by cases p; rfl)).mpr hbz_full,
          (liftY .p210 by_ (fun p => by cases p; rfl)).mpr hby_full,
          (liftZX .p210 bx (fun p => by cases p; rfl)).mpr hbx_full,
          fun x h1 h2 hm => hbz_no x h1 h2 ((liftXZ .p210 x (fun p => by cases p; rfl)).mp hm),
          fun y h1 h2 hm => hby_no y h1 h2 ((liftY .p210 y (fun p => by cases p; rfl)).mp hm),
          fun z h1 h2 hm => hbx_no z h1 h2 ((liftZX .p210 z (fun p => by cases p; rfl)).mp hm)⟩

/-! ### Exact L_far case-split soundness -/

private theorem nodup_len_le_two {L : List Nat} {a b : Nat}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x = a ∨ x = b) : L.length ≤ 2 := by
  have h1 : (L.filter (fun x => x == a)).length ≤ 1 := by
    have hndf := nodup_filter (fun x => x == a) hnd
    match hf : L.filter (fun x => x == a) with
    | [] => simp
    | [_] => simp
    | u :: v :: _ =>
      exfalso
      have hm1 : u ∈ L.filter (fun x => x == a) := by simp [hf]
      have hm2 : v ∈ L.filter (fun x => x == a) := by simp [hf]
      have hu : u = a := beq_iff_eq.mp (List.mem_filter.mp hm1).2
      have hv : v = a := beq_iff_eq.mp (List.mem_filter.mp hm2).2
      rw [hf] at hndf
      exact (List.nodup_cons.mp hndf).1 (by simp [hu, hv])
  have h2 : (L.filter (fun x => !(x == a))).length ≤ 1 := by
    have hndf := nodup_filter (fun x => !(x == a)) hnd
    match hf : L.filter (fun x => !(x == a)) with
    | [] => simp
    | [_] => simp
    | u :: v :: _ =>
      exfalso
      have hm1 : u ∈ L.filter (fun x => !(x == a)) := by simp [hf]
      have hm2 : v ∈ L.filter (fun x => !(x == a)) := by simp [hf]
      have h1m := List.mem_filter.mp hm1
      have h2m := List.mem_filter.mp hm2
      have hua : u ≠ a := fun h => by simp [h] at h1m
      have hva : v ≠ a := fun h => by simp [h] at h2m
      have hub : u = b := (hsub u h1m.1).resolve_left hua
      have hvb : v = b := (hsub v h2m.1).resolve_left hva
      rw [hf] at hndf
      exact (List.nodup_cons.mp hndf).1 (by simp [hub, hvb])
  have hpart := length_filter_add_neg L (fun x => x == a)
  omega

private theorem nodup_len_le_one {L : List Nat} {a : Nat}
    (hnd : L.Nodup) (hsub : ∀ x ∈ L, x = a) : L.length ≤ 1 := by
  match L with
  | [] => simp
  | [_] => simp
  | u :: v :: _ =>
    exfalso
    have hu := hsub u (by simp)
    have hv := hsub v (by simp)
    exact (List.nodup_cons.mp hnd).1 (by simp [hu, hv])

/-- **Theorem (L_far Case-Split Soundness).**
If the only possible full slices of `S` along `z` are `z0` and `h_far`, at least one slice
has `≤ 2n - 2` points unconditionally, and whenever `h_far` is full at least two slices
have `≤ 2n - 2` points, then `|S| ≤ n(2n - 1)`. -/
theorem lfar_case_split_sound {n z0 h_far : Nat} {S : List Pt3}
    (hn : 1 ≤ n) (hS : NoThreeInLine n S)
    (hfull_sub : ∀ z ∈ fullZ n S, z = z0 ∨ z = h_far)
    (hbase : 1 ≤ (deficZ n S).length)
    (hfar : h_far ∈ fullZ n S → 2 ≤ (deficZ n S).length) :
    S.length ≤ n * (2 * n - 1) := by
  have hcap := directional_capacity_bound hn hS
  have hnd : (fullZ n S).Nodup := nodup_filter _ List.nodup_range
  by_cases hh : h_far ∈ fullZ n S
  · have hfl := nodup_len_le_two hnd hfull_sub
    have hdl := hfar hh
    omega
  · have hfl := nodup_len_le_one hnd (fun z hz =>
      (hfull_sub z hz).resolve_right (fun heq => hh (heq ▸ hz)))
    omega

/-- Finite-candidate form matching `three_axis_ub.cpp`'s enumeration of `L_far ∈ cands`. -/
theorem lfar_candidate_split_sound {n z0 h_far : Nat} {S : List Pt3}
    {cands : List (List Pt2)}
    (hn : 1 ≤ n) (hS : NoThreeInLine n S)
    (hfull_sub : ∀ z ∈ fullZ n S, z = z0 ∨ z = h_far)
    (hbase : 1 ≤ (deficZ n S).length)
    (hmem : h_far ∈ fullZ n S → slice2D S h_far ∈ cands)
    (hkill : ∀ L ∈ cands, slice2D S h_far = L → 2 ≤ (deficZ n S).length) :
    S.length ≤ n * (2 * n - 1) :=
  lfar_case_split_sound hn hS hfull_sub hbase
    (fun hf => hkill (slice2D S h_far) (hmem hf) rfl)

/-! ### Exact 3D integer ray-stepping projection soundness -/

/-- **Theorem (3D Projection Soundness).**
For any valid `S ⊆ {0..n-1}^3` and distinct `p1, p2 ∈ S` with `(p2 - p1) = g · (su, sv, sw)`
(`g ≠ 0`), every distinct lattice point `q = p1 + k · (su, sv, sw)` along the ray is collinear
with `p1, p2` and therefore excluded from `S`. -/
theorem projection_sound_3d {n : Nat} {S : List Pt3}
    (hS : NoThreeInLine n S)
    {p1 p2 q : Pt3}
    (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (h12 : p1 ≠ p2)
    (hq1 : q ≠ p1) (hq2 : q ≠ p2)
    {g k su sv sw : Int} (_hg : g ≠ 0)
    (hx : (p2.x : Int) - p1.x = g * su)
    (hy : (p2.y : Int) - p1.y = g * sv)
    (hz : (p2.z : Int) - p1.z = g * sw)
    (hqx : (q.x : Int) - p1.x = k * su)
    (hqy : (q.y : Int) - p1.y = k * sv)
    (hqz : (q.z : Int) - p1.z = k * sw) :
    q ∉ S := by
  intro hq
  apply hS.2.2 p1 hp1 p2 hp2 q hq h12 hq1.symm hq2.symm
  simp only [collinear3, cross3, hx, hy, hz, hqx, hqy, hqz, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

end A399138
