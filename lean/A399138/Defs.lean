-- Zero-dependency Lean 4 core formalization for OEIS A399138 (dual bounds).
-- Pure Lean 4 standard library only (no Mathlib, no external packages, zero `sorry`).

namespace A399138

structure Pt3 where
  x : Nat
  y : Nat
  z : Nat
  deriving DecidableEq, Repr, BEq

structure Pt2 where
  r : Nat
  c : Nat
  deriving DecidableEq, Repr, BEq

def inGrid (n : Nat) (p : Pt3) : Prop :=
  p.x < n ∧ p.y < n ∧ p.z < n

def inGrid2 (n : Nat) (p : Pt2) : Prop :=
  p.r < n ∧ p.c < n

/-- Exact 3D integer cross product (p2 - p1) × (p3 - p1). -/
def cross3 (p1 p2 p3 : Pt3) : Int × Int × Int :=
  let ux : Int := (p2.x : Int) - (p1.x : Int)
  let uy : Int := (p2.y : Int) - (p1.y : Int)
  let uz : Int := (p2.z : Int) - (p1.z : Int)
  let vx : Int := (p3.x : Int) - (p1.x : Int)
  let vy : Int := (p3.y : Int) - (p1.y : Int)
  let vz : Int := (p3.z : Int) - (p1.z : Int)
  (uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx)

/-- Exact 2D integer cross product (p2 - p1) × (p3 - p1). -/
def cross2 (p1 p2 p3 : Pt2) : Int :=
  ((p2.r : Int) - (p1.r : Int)) * ((p3.c : Int) - (p1.c : Int)) -
  ((p2.c : Int) - (p1.c : Int)) * ((p3.r : Int) - (p1.r : Int))

def collinear3 (p1 p2 p3 : Pt3) : Prop :=
  cross3 p1 p2 p3 = (0, 0, 0)

def collinear2 (p1 p2 p3 : Pt2) : Prop :=
  cross2 p1 p2 p3 = 0

/-- A finite list of distinct grid points in {0..n-1}^3 with no three collinear. -/
def NoThreeInLine (n : Nat) (S : List Pt3) : Prop :=
  S.Nodup ∧
  (∀ p ∈ S, inGrid n p) ∧
  (∀ p1 ∈ S, ∀ p2 ∈ S, ∀ p3 ∈ S,
    p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 → ¬ collinear3 p1 p2 p3)

/-- A valid 2D no-three-in-line subset of {0..n-1}^2. -/
def NoThreeInLine2 (n : Nat) (L : List Pt2) : Prop :=
  L.Nodup ∧
  (∀ p ∈ L, inGrid2 n p) ∧
  (∀ p1 ∈ L, ∀ p2 ∈ L, ∀ p3 ∈ L,
    p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 → ¬ collinear2 p1 p2 p3)

/-- A full (2n-point) planar layer in {0..n-1}^2. -/
def IsFullLayer (n : Nat) (L : List Pt2) : Prop :=
  L.length = 2 * n ∧ NoThreeInLine2 n L

def sliceAt (S : List Pt3) (z : Nat) : List Pt3 :=
  S.filter (fun p => p.z == z)

def rowAt (S : List Pt3) (x z : Nat) : List Pt3 :=
  S.filter (fun p => p.x == x && p.z == z)

def slice2D (S : List Pt3) (z : Nat) : List Pt2 :=
  (sliceAt S z).map (fun p => ⟨p.x, p.y⟩)

def fullHeights (n : Nat) (S : List Pt3) : List Nat :=
  (List.range n).filter (fun z => (sliceAt S z).length == 2 * n)

/-! ### Helper theorems for counting filtered lists -/

theorem nodup_filter {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) : (L.filter p).Nodup :=
  h.sublist List.filter_sublist

theorem nodup_map_inj_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have := hinj b (by simp [hb]) a (by simp) hfb
    exact hnd'.1 (this ▸ hb)

theorem sum_map_le_sum_map {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_const_mul {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem length_filter_add_neg {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> simp <;> omega

theorem sum_filter_range {α : Type} (L : List α) (f : α → Nat) (bound : Nat)
    (hbound : ∀ a ∈ L, f a < bound) :
    ((List.range bound).map (fun i => (L.filter (fun a => f a == i)).length)).sum = L.length := by
  induction L with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    induction bound with
    | zero => simp
    | succ b ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simpa using ih
  | cons a t ih =>
    have ha : f a < bound := hbound a (by simp)
    have ht : ∀ x ∈ t, f x < bound := fun x hx => hbound x (by simp [hx])
    have iht := ih ht
    have hsplit : ∀ (R : List Nat),
        (R.map (fun i => ((a :: t).filter (fun x => f x == i)).length)).sum =
        (R.map (fun i => (t.filter (fun x => f x == i)).length)).sum +
        (R.map (fun i => if f a == i then 1 else 0)).sum := by
      intro R
      induction R with
      | nil => simp
      | cons i rs ihr =>
        simp only [List.map_cons, List.sum_cons]
        rw [List.filter_cons]
        cases hfi : (f a == i)
        · simp only [Bool.false_eq_true, ↓reduceIte, ihr]; omega
        · simp only [↓reduceIte, List.length_cons, ihr]; omega
    have hones : ∀ (m : Nat), f a < m →
        ((List.range m).map (fun i => if f a == i then 1 else 0)).sum = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        by_cases h : f a = m
        · subst h
          have hzero : ∀ (R : List Nat), (∀ i ∈ R, i < f a) →
              (R.map (fun i => if f a == i then 1 else 0)).sum = 0 := by
            intro R hR
            induction R with
            | nil => simp
            | cons r rs ihr =>
              have hr : r < f a := hR r (by simp)
              have hne : (f a == r) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hr)
              simp only [List.map_cons, List.sum_cons, hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact ihr (fun i hi => hR i (by simp [hi]))
          rw [hzero (List.range (f a)) (fun i hi => List.mem_range.mp hi)]
          simp
        · have hlt : f a < m := by omega
          have hne : (f a == m) = false := beq_eq_false_iff_ne.mpr h
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ihm hlt
    rw [hsplit, iht, hones bound ha]
    simp

/-! ### Lemma 1: Elementary slice bound and full-layer upper bound -/

theorem row_card_le_two {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S) (x z : Nat) :
    (rowAt S x z).length ≤ 2 := by
  have hnd : (rowAt S x z).Nodup := nodup_filter _ hS.1
  match hrow : rowAt S x z with
  | [] => simp
  | [_] => simp
  | [_, _] => simp
  | p1 :: p2 :: p3 :: _ =>
    exfalso
    rw [hrow] at hnd
    have hm1 : p1 ∈ rowAt S x z := by simp [hrow]
    have hm2 : p2 ∈ rowAt S x z := by simp [hrow]
    have hm3 : p3 ∈ rowAt S x z := by simp [hrow]
    simp only [rowAt, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm1 hm2 hm3
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have h12 : p1 ≠ p2 := fun heq => hnd1.1 (by simp [heq])
    have h13 : p1 ≠ p3 := fun heq => hnd1.1 (by simp [heq])
    have h23 : p2 ≠ p3 := fun heq => hnd2.1 (by simp [heq])
    apply hS.2.2 p1 hm1.1 p2 hm2.1 p3 hm3.1 h12 h13 h23
    simp [collinear3, cross3, hm1.2.1, hm1.2.2, hm2.2.1, hm2.2.2, hm3.2.1, hm3.2.2]

theorem slice_card_le_two_mul {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S) (z : Nat) :
    (sliceAt S z).length ≤ 2 * n := by
  have hsum := sum_filter_range (sliceAt S z) Pt3.x n (fun p hp =>
    (hS.2.1 p (List.mem_filter.mp hp).1).1)
  rw [← hsum]
  have hle : ((List.range n).map (fun x => ((sliceAt S z).filter (fun p => p.x == x)).length)).sum ≤
      ((List.range n).map (fun _ => 2)).sum := by
    apply sum_map_le_sum_map
    intro x _
    have heq : (sliceAt S z).filter (fun p => p.x == x) = rowAt S x z := by
      simp only [sliceAt, rowAt, List.filter_filter]
    rw [heq]
    exact row_card_le_two hS x z
  rw [sum_const_mul, List.length_range] at hle
  rwa [Nat.mul_comm n 2] at hle

/-- **Lemma 1.** If `S ⊆ {0..n-1}^3` has no three collinear points and at most `F`
horizontal slices attain the full `2n` points, then `|S| ≤ 2n^2 - (n - F)`. -/
theorem lemma1_upper_bound {n F : Nat} {S : List Pt3}
    (hS : NoThreeInLine n S)
    (hF : (fullHeights n S).length ≤ F) :
    S.length ≤ 2 * n * n - (n - F) := by
  have hsum := sum_filter_range S Pt3.z n (fun p hp => (hS.2.1 p hp).2.2)
  rw [← hsum]
  have hbound : ((List.range n).map (fun z => (sliceAt S z).length)).sum ≤
      ((List.range n).map (fun z => if (sliceAt S z).length == 2 * n then 2 * n else 2 * n - 1)).sum := by
    apply sum_map_le_sum_map
    intro z _
    have hs := slice_card_le_two_mul hS z
    by_cases heq : (sliceAt S z).length = 2 * n
    · simp [heq]
    · simp [heq]; omega
  have hsplit_rhs : ∀ (c : Nat) (R : List Nat) (p : Nat → Bool), 0 < c →
      (R.map (fun z => if p z then c else c - 1)).sum + (R.filter (fun z => !p z)).length =
      R.length * c := by
    intro c R p hc
    induction R with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, Nat.succ_mul]
      cases p r <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have hsr : ((List.range n).map (fun z => if (sliceAt S z).length == 2 * n then 2 * n else 2 * n - 1)).sum +
      ((List.range n).filter (fun z => !((sliceAt S z).length == 2 * n))).length = (List.range n).length * (2 * n) := by
    by_cases hn : n = 0
    · subst hn; simp
    · exact hsplit_rhs (2 * n) (List.range n) (fun z => (sliceAt S z).length == 2 * n) (by omega)
  have hpart := length_filter_add_neg (List.range n) (fun z => (sliceAt S z).length == 2 * n)
  rw [List.length_range] at hsr hpart
  have hf_eq : ((List.range n).filter (fun z => (sliceAt S z).length == 2 * n)).length =
      (fullHeights n S).length := rfl
  rw [hf_eq] at hpart
  change ((List.range n).map (fun z => (sliceAt S z).length)).sum ≤ 2 * n * n - (n - F)
  have hmul : n * (2 * n) = 2 * n * n := by
    rw [Nat.mul_comm n (2 * n), Nat.mul_assoc]
  rw [hmul] at hsr
  omega

/-! ### Full planar layers extracted from a 3D admissible set -/

theorem slice2D_nodup_of_no3 {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S) (z : Nat) :
    (slice2D S z).Nodup := by
  apply nodup_map_inj_on (nodup_filter _ hS.1)
  intro p1 hp1 p2 hp2 heq
  have hz1 : p1.z = z := beq_iff_eq.mp (List.mem_filter.mp hp1).2
  have hz2 : p2.z = z := beq_iff_eq.mp (List.mem_filter.mp hp2).2
  have hx : p1.x = p2.x := congrArg Pt2.r heq
  have hy : p1.y = p2.y := congrArg Pt2.c heq
  cases p1; cases p2; simp_all

theorem slice2D_isFullLayer {n : Nat} {S : List Pt3} (hS : NoThreeInLine n S) {z : Nat}
    (hz : z ∈ fullHeights n S) :
    IsFullLayer n (slice2D S z) := by
  have hlen : (sliceAt S z).length = 2 * n := beq_iff_eq.mp (List.mem_filter.mp hz).2
  refine ⟨by simp [slice2D, hlen], slice2D_nodup_of_no3 hS z, ?_, ?_⟩
  · intro q hq
    simp only [slice2D, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have hpS := (List.mem_filter.mp hp).1
    have hg := hS.2.1 p hpS
    exact ⟨hg.1, hg.2.1⟩
  · intro q1 hq1 q2 hq2 q3 hq3 h12 h13 h23 hcol
    simp only [slice2D, List.mem_map] at hq1 hq2 hq3
    rcases hq1 with ⟨p1, hp1, rfl⟩
    rcases hq2 with ⟨p2, hp2, rfl⟩
    rcases hq3 with ⟨p3, hp3, rfl⟩
    have hp1S := (List.mem_filter.mp hp1).1
    have hp2S := (List.mem_filter.mp hp2).1
    have hp3S := (List.mem_filter.mp hp3).1
    have hz1 : p1.z = z := beq_iff_eq.mp (List.mem_filter.mp hp1).2
    have hz2 : p2.z = z := beq_iff_eq.mp (List.mem_filter.mp hp2).2
    have hz3 : p3.z = z := beq_iff_eq.mp (List.mem_filter.mp hp3).2
    have hp12 : p1 ≠ p2 := fun h => h12 (by subst h; rfl)
    have hp13 : p1 ≠ p3 := fun h => h13 (by subst h; rfl)
    have hp23 : p2 ≠ p3 := fun h => h23 (by subst h; rfl)
    apply hS.2.2 p1 hp1S p2 hp2S p3 hp3S hp12 hp13 hp23
    simp only [collinear2, cross2] at hcol
    simp only [collinear3, cross3, hz1, hz2, hz3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · simp
    · simpa using hcol

/-! ### Lemma 2: Exact rational height-ratio characterization & affine invariance -/

/-- Exact integer collinearity condition across heights `z0 < z1 < z2` with reduced ratio `(a, b)`:
`(a + b) * p1 = b * p0 + a * p2` in both coordinates. -/
def tripleCompat2D (a b : Nat) (p0 p1 p2 : Pt2) : Prop :=
  (b : Int) * (p0.r : Int) + (a : Int) * (p2.r : Int) = ((a + b : Nat) : Int) * (p1.r : Int) ∧
  (b : Int) * (p0.c : Int) + (a : Int) * (p2.c : Int) = ((a + b : Nat) : Int) * (p1.c : Int)

instance (a b : Nat) (p0 p1 p2 : Pt2) : Decidable (tripleCompat2D a b p0 p1 p2) := by
  unfold tripleCompat2D; infer_instance

private theorem int_cross_x_factor (g a b r0 r1 r2 : Int) :
    (r1 - r0) * (g * (a + b)) - (g * a) * (r2 - r0) =
    -(g * (b * r0 + a * r2 - (a + b) * r1)) := by
  grind

private theorem int_cross_y_factor (g a b c0 c1 c2 : Int) :
    (g * a) * (c2 - c0) - (c1 - c0) * (g * (a + b)) =
    g * (b * c0 + a * c2 - (a + b) * c1) := by
  grind

private theorem int_cross_z_of_xy (a b r0 r1 r2 c0 c1 c2 : Int)
    (hx : b * r0 + a * r2 = (a + b) * r1)
    (hy : b * c0 + a * c2 = (a + b) * c1) :
    a * ((r1 - r0) * (c2 - c0) - (c1 - c0) * (r2 - r0)) = 0 := by
  grind

/-- **Lemma 2a.** For points at heights `z0 < z1 < z2` with reduced ratio
`a = (z1 - z0) / gcd`, `b = (z2 - z1) / gcd`, three points are collinear in `ℝ³`
iff `(a + b) * p1 = b * p0 + a * p2` coordinatewise. -/
theorem lemma2_collinear_iff_ratio (p0 p1 p2 : Pt2) {z0 z1 z2 : Nat}
    (h01 : z0 < z1) (h12 : z1 < z2) :
    let d1 := z1 - z0
    let d2 := z2 - z1
    let g := Nat.gcd d1 d2
    let a := d1 / g
    let b := d2 / g
    collinear3 ⟨p0.r, p0.c, z0⟩ ⟨p1.r, p1.c, z1⟩ ⟨p2.r, p2.c, z2⟩ ↔
    tripleCompat2D a b p0 p1 p2 := by
  intro d1 d2 g a b
  have hd1_pos : 0 < d1 := by omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d2 hd1_pos
  have hg_d1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
  have hg_d2 : g ∣ d2 := Nat.gcd_dvd_right d1 d2
  have hda : d1 = g * a := (Nat.mul_div_cancel' hg_d1).symm
  have hdb : d2 = g * b := (Nat.mul_div_cancel' hg_d2).symm
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun ha0 => by
    rw [ha0, Nat.mul_zero] at hda; omega)
  have hg_int_ne : (g : Int) ≠ 0 := by omega
  have ha_int_ne : (a : Int) ≠ 0 := by omega
  have hdz1 : (z1 : Int) - (z0 : Int) = (g : Int) * (a : Int) := by
    have : (d1 : Int) = (g : Int) * (a : Int) := by exact_mod_cast hda
    omega
  have hdz2 : (z2 : Int) - (z0 : Int) = (g : Int) * ((a : Int) + (b : Int)) := by
    have hsum_nat : d1 + d2 = g * (a + b) := by rw [hda, hdb, Nat.mul_add]
    have : (d1 : Int) + (d2 : Int) = (g : Int) * ((a : Int) + (b : Int)) := by exact_mod_cast hsum_nat
    omega
  constructor
  · intro hcol
    simp only [collinear3, cross3, Prod.mk.injEq] at hcol
    rcases hcol with ⟨hcx, hcy, _⟩
    rw [hdz1, hdz2] at hcx hcy
    have hfx := int_cross_x_factor (g : Int) (a : Int) (b : Int) (p0.c : Int) (p1.c : Int) (p2.c : Int)
    have hfy := int_cross_y_factor (g : Int) (a : Int) (b : Int) (p0.r : Int) (p1.r : Int) (p2.r : Int)
    have hx_mul : (g : Int) * ((b : Int) * (p0.r : Int) + (a : Int) * (p2.r : Int) -
        ((a : Int) + (b : Int)) * (p1.r : Int)) = 0 := by omega
    have hy_mul : (g : Int) * ((b : Int) * (p0.c : Int) + (a : Int) * (p2.c : Int) -
        ((a : Int) + (b : Int)) * (p1.c : Int)) = 0 := by omega
    have hx0 := (Int.mul_eq_zero.mp hx_mul).resolve_left hg_int_ne
    have hy0 := (Int.mul_eq_zero.mp hy_mul).resolve_left hg_int_ne
    constructor <;> (simp only [Int.natCast_add]; omega)
  · rintro ⟨hx, hy⟩
    simp only [Int.natCast_add] at hx hy
    simp only [collinear3, cross3, Prod.mk.injEq]
    rw [hdz1, hdz2]
    refine ⟨?_, ?_, ?_⟩
    · have hfx := int_cross_x_factor (g : Int) (a : Int) (b : Int) (p0.c : Int) (p1.c : Int) (p2.c : Int)
      have h0 : (b : Int) * (p0.c : Int) + (a : Int) * (p2.c : Int) - ((a : Int) + (b : Int)) * (p1.c : Int) = 0 := by omega
      rw [hfx, h0, Int.mul_zero, Int.neg_zero]
    · have hfy := int_cross_y_factor (g : Int) (a : Int) (b : Int) (p0.r : Int) (p1.r : Int) (p2.r : Int)
      have h0 : (b : Int) * (p0.r : Int) + (a : Int) * (p2.r : Int) - ((a : Int) + (b : Int)) * (p1.r : Int) = 0 := by omega
      rw [hfy, h0, Int.mul_zero]
    · exact (Int.mul_eq_zero.mp (int_cross_z_of_xy (a : Int) (b : Int)
        (p0.r : Int) (p1.r : Int) (p2.r : Int) (p0.c : Int) (p1.c : Int) (p2.c : Int) hx hy)).resolve_left ha_int_ne

/-- A list of full layers realizes height sequence `hs` if every triple `(h_i < h_j < h_k)`
has no three collinear points across `(L_i, L_j, L_k)`. -/
def LayersCompat (hs : List Nat) (Ls : List (List Pt2)) : Prop :=
  ∃ hlen : hs.length = Ls.length,
    ∀ (i j k : Nat) (hi : i < hs.length) (hj : j < hs.length) (hk : k < hs.length),
      hs[i] < hs[j] → hs[j] < hs[k] →
      ∀ p0 ∈ Ls[i]'(hlen ▸ hi), ∀ p1 ∈ Ls[j]'(hlen ▸ hj), ∀ p2 ∈ Ls[k]'(hlen ▸ hk),
        ¬ tripleCompat2D
            ((hs[j] - hs[i]) / Nat.gcd (hs[j] - hs[i]) (hs[k] - hs[j]))
            ((hs[k] - hs[j]) / Nat.gcd (hs[j] - hs[i]) (hs[k] - hs[j]))
            p0 p1 p2

/-- A normalized height pattern `pat` is forbidden at cube side `n` if no tuple of
full `2n`-point planar layers realizes `pat`. -/
def PatternForbidden (n : Nat) (pat : List Nat) : Prop :=
  ∀ Ls : List (List Pt2),
    (∀ L ∈ Ls, IsFullLayer n L) → ¬ LayersCompat pat Ls

/-- Affine scaling preserves reduced ratios. -/
theorem reduced_ratio_scale (d1 d2 c : Nat) (hc : 0 < c) :
    (c * d1) / Nat.gcd (c * d1) (c * d2) = d1 / Nat.gcd d1 d2 ∧
    (c * d2) / Nat.gcd (c * d1) (c * d2) = d2 / Nat.gcd d1 d2 := by
  have hg : Nat.gcd (c * d1) (c * d2) = c * Nat.gcd d1 d2 := Nat.gcd_mul_left c d1 d2
  rw [hg, Nat.mul_div_mul_left d1 _ hc, Nat.mul_div_mul_left d2 _ hc]
  exact ⟨rfl, rfl⟩

/-- **Lemma 2b (Affine & Reversal Invariance).**
If `pat` is forbidden at side `n`, then any subset `H` containing an affine image
`t + c * p` or reversed image `t + c * (span - p)` (`c ≥ 1`, `∀ p ∈ pat, p ≤ span`)
cannot consist entirely of full layers in a valid 3D no-three-in-line set. -/
theorem lemma2_affine_image_forbidden {n : Nat} {pat : List Nat}
    (hforb : PatternForbidden n pat)
    (t c : Nat) (hc : 0 < c) (rev : Bool) (span : Nat)
    (hspan : ∀ p ∈ pat, p ≤ span) :
    let img := pat.map (fun p => if rev then t + c * (span - p) else t + c * p)
    ∀ Ls : List (List Pt2), (∀ L ∈ Ls, IsFullLayer n L) → ¬ LayersCompat img Ls := by
  intro img Ls hfull ⟨hlen_img, hcompat⟩
  have hlen : pat.length = Ls.length := by
    simpa [img] using hlen_img
  apply hforb Ls hfull
  refine ⟨hlen, ?_⟩
  intro i j k hi hj hk hij hjk p0 hp0 p1 hp1 p2 hp2 htrip
  have hi' : i < img.length := by simpa [img] using hi
  have hj' : j < img.length := by simpa [img] using hj
  have hk' : k < img.length := by simpa [img] using hk
  cases rev
  · have hvi : img[i]'hi' = t + c * pat[i] := by simp [img]
    have hvj : img[j]'hj' = t + c * pat[j] := by simp [img]
    have hvk : img[k]'hk' = t + c * pat[k] := by simp [img]
    have hlt1 : img[i]'hi' < img[j]'hj' := by
      rw [hvi, hvj]; have := Nat.mul_lt_mul_of_pos_left hij hc; omega
    have hlt2 : img[j]'hj' < img[k]'hk' := by
      rw [hvj, hvk]; have := Nat.mul_lt_mul_of_pos_left hjk hc; omega
    have hd1 : img[j]'hj' - img[i]'hi' = c * (pat[j] - pat[i]) := by
      rw [hvi, hvj, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
    have hd2 : img[k]'hk' - img[j]'hj' = c * (pat[k] - pat[j]) := by
      rw [hvj, hvk, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
    apply hcompat i j k hi' hj' hk' hlt1 hlt2 p0 hp0 p1 hp1 p2 hp2
    have hr := reduced_ratio_scale (pat[j] - pat[i]) (pat[k] - pat[j]) c hc
    simpa [hd1, hd2, hr.1, hr.2] using htrip
  · have hpi_le : pat[i] ≤ span := hspan _ (List.getElem_mem hi)
    have hpj_le : pat[j] ≤ span := hspan _ (List.getElem_mem hj)
    have hpk_le : pat[k] ≤ span := hspan _ (List.getElem_mem hk)
    have hvi : img[i]'hi' = t + c * (span - pat[i]) := by simp [img]
    have hvj : img[j]'hj' = t + c * (span - pat[j]) := by simp [img]
    have hvk : img[k]'hk' = t + c * (span - pat[k]) := by simp [img]
    have hlt1 : img[k]'hk' < img[j]'hj' := by
      rw [hvk, hvj]
      have : span - pat[k] < span - pat[j] := by omega
      have := Nat.mul_lt_mul_of_pos_left this hc; omega
    have hlt2 : img[j]'hj' < img[i]'hi' := by
      rw [hvj, hvi]
      have : span - pat[j] < span - pat[i] := by omega
      have := Nat.mul_lt_mul_of_pos_left this hc; omega
    have hd1 : img[j]'hj' - img[k]'hk' = c * (pat[k] - pat[j]) := by
      rw [hvj, hvk, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      congr 1; omega
    have hd2 : img[i]'hi' - img[j]'hj' = c * (pat[j] - pat[i]) := by
      rw [hvi, hvj, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      congr 1; omega
    apply hcompat k j i hk' hj' hi' hlt1 hlt2 p2 hp2 p1 hp1 p0 hp0
    have hr := reduced_ratio_scale (pat[k] - pat[j]) (pat[j] - pat[i]) c hc
    have hgc : Nat.gcd (pat[k] - pat[j]) (pat[j] - pat[i]) =
               Nat.gcd (pat[j] - pat[i]) (pat[k] - pat[j]) := Nat.gcd_comm _ _
    simp only [hd1, hd2, hr.1, hr.2, hgc]
    rcases htrip with ⟨hx, hy⟩
    constructor
    · simp only [Int.natCast_add] at hx ⊢; grind
    · simp only [Int.natCast_add] at hy ⊢; grind

/-- If `S` is a valid 3D no-three-in-line set, then any list of heights all belonging to
`fullHeights n S` realizes `LayersCompat` with the corresponding full planar layers. -/
theorem layersCompat_of_subset_fullHeights {n : Nat} {S : List Pt3}
    (hS : NoThreeInLine n S) {img : List Nat}
    (hsub : ∀ z ∈ img, z ∈ fullHeights n S) :
    ∃ Ls : List (List Pt2), (∀ L ∈ Ls, IsFullLayer n L) ∧ LayersCompat img Ls := by
  refine ⟨img.map (slice2D S), ?_, ⟨by simp, ?_⟩⟩
  · intro L hL
    simp only [List.mem_map] at hL
    rcases hL with ⟨z, hz, rfl⟩
    exact slice2D_isFullLayer hS (hsub z hz)
  · intro i j k hi hj hk hij hjk p0 hp0 p1 hp1 p2 hp2 htrip
    simp only [List.getElem_map, slice2D, List.mem_map] at hp0 hp1 hp2
    rcases hp0 with ⟨q0, hq0, rfl⟩
    rcases hp1 with ⟨q1, hq1, rfl⟩
    rcases hp2 with ⟨q2, hq2, rfl⟩
    have hq0S := (List.mem_filter.mp hq0).1
    have hq1S := (List.mem_filter.mp hq1).1
    have hq2S := (List.mem_filter.mp hq2).1
    have hz0 : q0.z = img[i] := beq_iff_eq.mp (List.mem_filter.mp hq0).2
    have hz1 : q1.z = img[j] := beq_iff_eq.mp (List.mem_filter.mp hq1).2
    have hz2 : q2.z = img[k] := beq_iff_eq.mp (List.mem_filter.mp hq2).2
    have h01 : q0 ≠ q1 := fun h => by rw [h] at hz0; omega
    have h02 : q0 ≠ q2 := fun h => by rw [h] at hz0; omega
    have h12 : q1 ≠ q2 := fun h => by rw [h] at hz1; omega
    have hcol : collinear3 ⟨q0.x, q0.y, img[i]⟩ ⟨q1.x, q1.y, img[j]⟩ ⟨q2.x, q2.y, img[k]⟩ :=
      (lemma2_collinear_iff_ratio ⟨q0.x, q0.y⟩ ⟨q1.x, q1.y⟩ ⟨q2.x, q2.y⟩ hij hjk).mpr htrip
    have hq0_eq : q0 = ⟨q0.x, q0.y, img[i]⟩ := by
      cases q0 with | mk x y z => simp only [Pt3.mk.injEq, true_and]; exact hz0
    have hq1_eq : q1 = ⟨q1.x, q1.y, img[j]⟩ := by
      cases q1 with | mk x y z => simp only [Pt3.mk.injEq, true_and]; exact hz1
    have hq2_eq : q2 = ⟨q2.x, q2.y, img[k]⟩ := by
      cases q2 with | mk x y z => simp only [Pt3.mk.injEq, true_and]; exact hz2
    apply hS.2.2 q0 hq0S q1 hq1S q2 hq2S h01 h02 h12
    simpa only [← hq0_eq, ← hq1_eq, ← hq2_eq] using hcol

/-- Predicate stating every pattern in `pats` is forbidden at side `n`. -/
def AllPatternsForbidden (n : Nat) (pats : List (List Nat)) : Prop :=
  ∀ pat ∈ pats, PatternForbidden n pat

/-- If `img` is an affine/reversed image of some forbidden pattern in `pats`, then
not all heights of `img` can belong to `fullHeights n S`. -/
theorem not_all_full_of_affine_forbidden {n : Nat} {S : List Pt3} {pats : List (List Nat)}
    (hS : NoThreeInLine n S)
    (hforb : AllPatternsForbidden n pats)
    {pat : List Nat} (hpat : pat ∈ pats)
    (t c : Nat) (hc : 0 < c) (rev : Bool) (span : Nat)
    (hspan : ∀ p ∈ pat, p ≤ span)
    (hsub : ∀ p ∈ pat, (if rev then t + c * (span - p) else t + c * p) ∈ fullHeights n S) :
    False := by
  let img := pat.map (fun p => if rev then t + c * (span - p) else t + c * p)
  have hsub' : ∀ z ∈ img, z ∈ fullHeights n S := by
    intro z hz
    simp only [img, List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩
    exact hsub p hp
  rcases layersCompat_of_subset_fullHeights hS hsub' with ⟨Ls, hfull, hcomp⟩
  exact lemma2_affine_image_forbidden (hforb pat hpat) t c hc rev span hspan Ls hfull hcomp

/-! ### Fast O(k^2 log k) canonical-direction checker for lower-bound witnesses -/

def igcd3 (a b c : Int) : Nat :=
  Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs

/-- Canonical primitive integer direction vector (normalized sign). -/
def canonDir (p1 p2 : Pt3) : Int × Int × Int :=
  let dx : Int := (p2.x : Int) - (p1.x : Int)
  let dy : Int := (p2.y : Int) - (p1.y : Int)
  let dz : Int := (p2.z : Int) - (p1.z : Int)
  let g : Int := (igcd3 dx dy dz : Int)
  let sx := dx / g
  let sy := dy / g
  let sz := dz / g
  if sx < 0 ∨ (sx == 0 && sy < 0) ∨ (sx == 0 && sy == 0 && sz < 0) then
    (-sx, -sy, -sz)
  else
    (sx, sy, sz)

def dirLt (a b : Int × Int × Int) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 < b.2.2)))

def checkStrictSorted : List (Int × Int × Int) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => dirLt a b && checkStrictSorted (b :: t)

def checkAnchor (p : Pt3) (rest : List Pt3) : Bool :=
  checkStrictSorted ((rest.map (canonDir p)).mergeSort (fun a b => dirLt a b))

def checkAllPairs : List Pt3 → Bool
  | [] => true
  | p :: rest => checkAnchor p rest && checkAllPairs rest

def checkInGrid (n : Nat) (S : List Pt3) : Bool :=
  S.all (fun p => p.x < n && p.y < n && p.z < n)

def checkStrictPt3 : List Pt3 → Bool
  | [] => true
  | [_] => true
  | a :: b :: t =>
    (a.x < b.x || (a.x == b.x && (a.y < b.y || (a.y == b.y && a.z < b.z)))) &&
    checkStrictPt3 (b :: t)

private theorem natAbs_eq_of_cross_eq {x1 x2 x3 y1 y2 y3 : Int}
    (hgx : Nat.gcd (Nat.gcd x1.natAbs x2.natAbs) x3.natAbs = 1)
    (hgy : Nat.gcd (Nat.gcd y1.natAbs y2.natAbs) y3.natAbs = 1)
    (hxy : x1 * y2 = x2 * y1) (hxz : x1 * y3 = x3 * y1) :
    x1.natAbs = y1.natAbs := by
  have h12 : x1.natAbs * y2.natAbs = x2.natAbs * y1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hxy
  have h13 : x1.natAbs * y3.natAbs = x3.natAbs * y1.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hxz
  have hdvd_y1 : x1.natAbs ∣ y1.natAbs := by
    have h1 : x1.natAbs ∣ y1.natAbs * x2.natAbs := ⟨y2.natAbs, by rw [Nat.mul_comm y1.natAbs, ← h12]⟩
    have h2 : x1.natAbs ∣ y1.natAbs * x3.natAbs := ⟨y3.natAbs, by rw [Nat.mul_comm y1.natAbs, ← h13]⟩
    have h3 : x1.natAbs ∣ y1.natAbs * x1.natAbs := Nat.dvd_mul_left _ _
    have h4 : x1.natAbs ∣ y1.natAbs * Nat.gcd x1.natAbs x2.natAbs := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h3 h1
    have h5 : x1.natAbs ∣ y1.natAbs * Nat.gcd (Nat.gcd x1.natAbs x2.natAbs) x3.natAbs := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h4 h2
    simpa [hgx] using h5
  have hdvd_x1 : y1.natAbs ∣ x1.natAbs := by
    have h1 : y1.natAbs ∣ x1.natAbs * y2.natAbs := ⟨x2.natAbs, by rw [h12, Nat.mul_comm x2.natAbs]⟩
    have h2 : y1.natAbs ∣ x1.natAbs * y3.natAbs := ⟨x3.natAbs, by rw [h13, Nat.mul_comm x3.natAbs]⟩
    have h3 : y1.natAbs ∣ x1.natAbs * y1.natAbs := Nat.dvd_mul_left _ _
    have h4 : y1.natAbs ∣ x1.natAbs * Nat.gcd y1.natAbs y2.natAbs := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h3 h1
    have h5 : y1.natAbs ∣ x1.natAbs * Nat.gcd (Nat.gcd y1.natAbs y2.natAbs) y3.natAbs := by
      rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd h4 h2
    simpa [hgy] using h5
  exact Nat.dvd_antisymm hdvd_y1 hdvd_x1

private theorem gcd3_cycle (x y z : Nat) :
    Nat.gcd (Nat.gcd z x) y = Nat.gcd (Nat.gcd x y) z := by
  calc Nat.gcd (Nat.gcd z x) y
      = Nat.gcd z (Nat.gcd x y) := Nat.gcd_assoc z x y
    _ = Nat.gcd (Nat.gcd x y) z := Nat.gcd_comm z _

private theorem prim_collinear_pm {a b c d e f : Int}
    (hga : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hgb : Nat.gcd (Nat.gcd d.natAbs e.natAbs) f.natAbs = 1)
    (h1 : b * f = c * e) (h2 : c * d = a * f) (h3 : a * e = b * d) :
    (a = d ∧ b = e ∧ c = f) ∨ (a = -d ∧ b = -e ∧ c = -f) := by
  have ha_abs : a.natAbs = d.natAbs := natAbs_eq_of_cross_eq hga hgb h3 h2.symm
  have hb_abs : b.natAbs = e.natAbs := natAbs_eq_of_cross_eq
    (by rw [Nat.gcd_comm b.natAbs a.natAbs]; exact hga)
    (by rw [Nat.gcd_comm e.natAbs d.natAbs]; exact hgb)
    h3.symm h1
  have hc_abs : c.natAbs = f.natAbs := natAbs_eq_of_cross_eq
    (by rw [gcd3_cycle]; exact hga)
    (by rw [gcd3_cycle]; exact hgb)
    h2 h1.symm
  have hsign : ∀ x y : Int, x.natAbs = y.natAbs → x = y ∨ x = -y := fun _ _ h => by omega
  have hcross_sign : ∀ x1 x2 y1 y2 : Int, x1 * y2 = x2 * y1 →
      x1 = y1 → x2 = -y2 → y1 = 0 ∨ y2 = 0 := by
    intro x1 x2 y1 y2 h hx1 hx2
    rw [hx1, hx2, Int.neg_mul] at h
    have h2z : (2 : Int) * (y1 * y2) = 0 := by grind
    exact Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h2z).resolve_left (by decide))
  have hcross_sign' : ∀ x1 x2 y1 y2 : Int, x1 * y2 = x2 * y1 →
      x1 = -y1 → x2 = y2 → y1 = 0 ∨ y2 = 0 := by
    intro x1 x2 y1 y2 h hx1 hx2
    rw [hx1, hx2, Int.neg_mul] at h
    have h2z : (2 : Int) * (y1 * y2) = 0 := by grind
    exact Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h2z).resolve_left (by decide))
  rcases hsign a d ha_abs with ha | ha <;>
  rcases hsign b e hb_abs with hb | hb <;>
  rcases hsign c f hc_abs with hc | hc
  · exact Or.inl ⟨ha, hb, hc⟩
  · rcases hcross_sign a c d f h2.symm ha hc with hd0 | hf0
    · rcases hcross_sign b c e f h1 hb hc with he0 | hf0
      · exact Or.inr ⟨by omega, by omega, hc⟩
      · exact Or.inl ⟨ha, hb, by omega⟩
    · exact Or.inl ⟨ha, hb, by omega⟩
  · rcases hcross_sign a b d e h3 ha hb with hd0 | he0
    · rcases hcross_sign c b f e h1.symm hc hb with hf0 | he0
      · exact Or.inr ⟨by omega, hb, by omega⟩
      · exact Or.inl ⟨ha, by omega, hc⟩
    · exact Or.inl ⟨ha, by omega, hc⟩
  · rcases hcross_sign a b d e h3 ha hb with hd0 | he0
    · exact Or.inr ⟨by omega, hb, hc⟩
    · rcases hcross_sign a c d f h2.symm ha hc with hd0 | hf0
      · exact Or.inr ⟨by omega, hb, hc⟩
      · exact Or.inl ⟨ha, by omega, by omega⟩
  · rcases hcross_sign' a b d e h3 ha hb with hd0 | he0
    · exact Or.inl ⟨by omega, hb, hc⟩
    · rcases hcross_sign' a c d f h2.symm ha hc with hd0 | hf0
      · exact Or.inl ⟨by omega, hb, hc⟩
      · exact Or.inr ⟨ha, by omega, by omega⟩
  · rcases hcross_sign' a b d e h3 ha hb with hd0 | he0
    · rcases hcross_sign' c b f e h1.symm hc hb with hf0 | he0
      · exact Or.inl ⟨by omega, hb, by omega⟩
      · exact Or.inr ⟨ha, by omega, hc⟩
    · exact Or.inr ⟨ha, by omega, hc⟩
  · rcases hcross_sign' a c d f h2.symm ha hc with hd0 | hf0
    · rcases hcross_sign' b c e f h1 hb hc with he0 | hf0
      · exact Or.inl ⟨by omega, by omega, hc⟩
      · exact Or.inr ⟨ha, hb, by omega⟩
    · exact Or.inr ⟨ha, hb, by omega⟩
  · exact Or.inr ⟨ha, hb, hc⟩

/-- If three points are collinear and distinct, they share the same canonical direction from `p1`. -/
theorem canonDir_eq_of_collinear {p1 p2 p3 : Pt3}
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (hcol : collinear3 p1 p2 p3) :
    canonDir p1 p2 = canonDir p1 p3 := by
  have h12_nz : ((p2.x : Int) - p1.x) ≠ 0 ∨ ((p2.y : Int) - p1.y) ≠ 0 ∨ ((p2.z : Int) - p1.z) ≠ 0 := by
    by_cases hx : p1.x = p2.x
    · by_cases hy : p1.y = p2.y
      · by_cases hz : p1.z = p2.z
        · exfalso; apply h12; cases p1; cases p2; simp_all
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  have h13_nz : ((p3.x : Int) - p1.x) ≠ 0 ∨ ((p3.y : Int) - p1.y) ≠ 0 ∨ ((p3.z : Int) - p1.z) ≠ 0 := by
    by_cases hx : p1.x = p3.x
    · by_cases hy : p1.y = p3.y
      · by_cases hz : p1.z = p3.z
        · exfalso; apply h13; cases p1; cases p3; simp_all
        · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
  unfold canonDir
  let dx1 : Int := (p2.x : Int) - p1.x
  let dy1 : Int := (p2.y : Int) - p1.y
  let dz1 : Int := (p2.z : Int) - p1.z
  let dx2 : Int := (p3.x : Int) - p1.x
  let dy2 : Int := (p3.y : Int) - p1.y
  let dz2 : Int := (p3.z : Int) - p1.z
  let g1 : Nat := igcd3 dx1 dy1 dz1
  let g2 : Nat := igcd3 dx2 dy2 dz2
  have hg_pos_of_nz : ∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < igcd3 x y z := by
    intro x y z hnz
    unfold igcd3
    by_cases hz : z.natAbs = 0
    · by_cases hy : y.natAbs = 0
      · have hx : x.natAbs ≠ 0 := by omega
        exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
      · exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ (by omega))
    · exact Nat.gcd_pos_of_pos_right _ (by omega)
  have hg1_pos : 0 < g1 := hg_pos_of_nz dx1 dy1 dz1 h12_nz
  have hg2_pos : 0 < g2 := hg_pos_of_nz dx2 dy2 dz2 h13_nz
  have hdvd_int : ∀ (g : Nat) (x : Int), g ∣ x.natAbs → (g : Int) ∣ x := by
    intro g x h
    have : ((g : Nat) : Int) ∣ (x.natAbs : Int) := Int.natCast_dvd_natCast.mpr h
    exact (Int.dvd_natAbs).mp this
  have hdvd1x : (g1 : Int) ∣ dx1 := hdvd_int g1 dx1 (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hdvd1y : (g1 : Int) ∣ dy1 := hdvd_int g1 dy1 (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hdvd1z : (g1 : Int) ∣ dz1 := hdvd_int g1 dz1 (Nat.gcd_dvd_right _ _)
  have hdvd2x : (g2 : Int) ∣ dx2 := hdvd_int g2 dx2 (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hdvd2y : (g2 : Int) ∣ dy2 := hdvd_int g2 dy2 (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hdvd2z : (g2 : Int) ∣ dz2 := hdvd_int g2 dz2 (Nat.gcd_dvd_right _ _)
  let ux := dx1 / (g1 : Int)
  let uy := dy1 / (g1 : Int)
  let uz := dz1 / (g1 : Int)
  let vx := dx2 / (g2 : Int)
  let vy := dy2 / (g2 : Int)
  let vz := dz2 / (g2 : Int)
  have hdx1 : dx1 = (g1 : Int) * ux := (Int.mul_ediv_cancel' hdvd1x).symm
  have hdy1 : dy1 = (g1 : Int) * uy := (Int.mul_ediv_cancel' hdvd1y).symm
  have hdz1 : dz1 = (g1 : Int) * uz := (Int.mul_ediv_cancel' hdvd1z).symm
  have hdx2 : dx2 = (g2 : Int) * vx := (Int.mul_ediv_cancel' hdvd2x).symm
  have hdy2 : dy2 = (g2 : Int) * vy := (Int.mul_ediv_cancel' hdvd2y).symm
  have hdz2 : dz2 = (g2 : Int) * vz := (Int.mul_ediv_cancel' hdvd2z).symm
  have hgcd_prim : ∀ (g : Nat) (x y z u v w : Int), 0 < g → igcd3 x y z = g →
      x = (g : Int) * u → y = (g : Int) * v → z = (g : Int) * w →
      Nat.gcd (Nat.gcd u.natAbs v.natAbs) w.natAbs = 1 := by
    intro g x y z u v w hgp hgg hx hy hz
    have hmul : g * Nat.gcd (Nat.gcd u.natAbs v.natAbs) w.natAbs = g := by
      have hxa : x.natAbs = g * u.natAbs := by rw [hx, Int.natAbs_mul, Int.natAbs_natCast]
      have hya : y.natAbs = g * v.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_natCast]
      have hza : z.natAbs = g * w.natAbs := by rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
      calc g * Nat.gcd (Nat.gcd u.natAbs v.natAbs) w.natAbs
          = Nat.gcd (g * Nat.gcd u.natAbs v.natAbs) (g * w.natAbs) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (Nat.gcd (g * u.natAbs) (g * v.natAbs)) (g * w.natAbs) := by rw [← Nat.gcd_mul_left]
        _ = g := by rw [← hxa, ← hya, ← hza]; exact hgg
    exact Nat.eq_of_mul_eq_mul_left hgp (by simpa using hmul)
  have hgcd_u := hgcd_prim g1 dx1 dy1 dz1 ux uy uz hg1_pos rfl hdx1 hdy1 hdz1
  have hgcd_v := hgcd_prim g2 dx2 dy2 dz2 vx vy vz hg2_pos rfl hdx2 hdy2 hdz2
  have hcancel_cross : ∀ (a1 a2 b1 b2 : Int),
      ((g1 : Int) * a1) * ((g2 : Int) * b2) - ((g1 : Int) * a2) * ((g2 : Int) * b1) = 0 →
      a1 * b2 = a2 * b1 := by
    intro a1 a2 b1 b2 h
    have hfac : ((g1 : Int) * (g2 : Int)) * (a1 * b2 - a2 * b1) = 0 := by
      have e1 : ((g1 : Int) * a1) * ((g2 : Int) * b2) = ((g1 : Int) * (g2 : Int)) * (a1 * b2) := by ac_rfl
      have e2 : ((g1 : Int) * a2) * ((g2 : Int) * b1) = ((g1 : Int) * (g2 : Int)) * (a2 * b1) := by ac_rfl
      rw [Int.mul_sub, ← e1, ← e2]; exact h
    have hne : ((g1 : Int) * (g2 : Int)) ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with h1 | h2 <;> omega
    have := (Int.mul_eq_zero.mp hfac).resolve_left hne
    omega
  simp only [collinear3, cross3, Prod.mk.injEq] at hcol
  have hc1 := hcancel_cross uy uz vy vz (by rw [← hdy1, ← hdz1, ← hdy2, ← hdz2]; exact hcol.1)
  have hc2 := hcancel_cross uz ux vz vx (by rw [← hdz1, ← hdx1, ← hdz2, ← hdx2]; exact hcol.2.1)
  have hc3 := hcancel_cross ux uy vx vy (by rw [← hdx1, ← hdy1, ← hdx2, ← hdy2]; exact hcol.2.2)
  change (if ux < 0 ∨ (ux == 0 && decide (uy < 0)) = true ∨ (ux == 0 && uy == 0 && decide (uz < 0)) = true then (-ux, -uy, -uz) else (ux, uy, uz)) =
         (if vx < 0 ∨ (vx == 0 && decide (vy < 0)) = true ∨ (vx == 0 && vy == 0 && decide (vz < 0)) = true then (-vx, -vy, -vz) else (vx, vy, vz))
  rcases prim_collinear_pm hgcd_u hgcd_v hc1 hc2 hc3 with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · rw [hx, hy, hz]
  · rw [hx, hy, hz]
    have hneg_if : ∀ (a b c : Int),
        (if (-a) < 0 ∨ ((-a) == 0 && decide ((-b) < 0)) = true ∨ ((-a) == 0 && (-b) == 0 && decide ((-c) < 0)) = true then (-(-a), -(-b), -(-c)) else (-a, -b, -c)) =
        (if a < 0 ∨ (a == 0 && decide (b < 0)) = true ∨ (a == 0 && b == 0 && decide (c < 0)) = true then (-a, -b, -c) else (a, b, c)) := by
      intro a b c
      simp only [Int.neg_neg]
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb
          by_cases hc : c = 0
          · subst hc; decide
          · by_cases hcp : c < 0
            · have hpos : ¬ (0 < c) := by omega
              simp [hcp, hpos]
            · have hpos : 0 < c := by omega
              simp [hcp, hpos]
        · by_cases hbp : b < 0
          · have hpos : ¬ (0 < b) := by omega
            simp [hb, hbp, hpos]
          · have hpos : 0 < b := by omega
            simp [hb, hbp, hpos]
      · by_cases hap : a < 0
        · have hpos : ¬ (0 < a) := by omega
          have hna : (-a == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have ha0 : (a == 0) = false := beq_eq_false_iff_ne.mpr ha
          simp [hap, hpos, hna, ha0]
        · have hpos : 0 < a := by omega
          have hna : (-a == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have ha0 : (a == 0) = false := beq_eq_false_iff_ne.mpr ha
          simp [hap, hpos, hna, ha0]
    exact hneg_if vx vy vz

theorem dirLt_irrefl (a : Int × Int × Int) : dirLt a a = false := by
  simp [dirLt]

theorem dirLt_trans {a b c : Int × Int × Int} (h1 : dirLt a b = true) (h2 : dirLt b c = true) :
    dirLt a c = true := by
  simp only [dirLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

theorem nodup_of_checkStrictSorted : ∀ (L : List (Int × Int × Int)),
    checkStrictSorted L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [checkStrictSorted, Bool.and_eq_true] at h
    have hnd_bt := nodup_of_checkStrictSorted (b :: t) h.2
    have hlt_all : ∀ u v rs, dirLt u v = true → checkStrictSorted (v :: rs) = true →
        ∀ x ∈ v :: rs, dirLt u x = true := by
      intro u v rs huv hss
      induction rs generalizing v with
      | nil => intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ huv
      | cons w ws ih =>
        simp only [checkStrictSorted, Bool.and_eq_true] at hss
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact huv
        · exact ih w (dirLt_trans huv hss.1) hss.2 x hx'
    refine List.nodup_cons.mpr ⟨?_, hnd_bt⟩
    intro ha
    have := hlt_all a b t h.1 h.2 a ha
    rw [dirLt_irrefl] at this
    exact Bool.false_ne_true this

theorem nodup_map_of_checkAnchor {p : Pt3} {rest : List Pt3}
    (h : checkAnchor p rest = true) : (rest.map (canonDir p)).Nodup := by
  unfold checkAnchor at h
  exact (List.mergeSort_perm _ _).nodup_iff.mp (nodup_of_checkStrictSorted _ h)

theorem nodup_of_checkStrictPt3 : ∀ (L : List Pt3), checkStrictPt3 L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [checkStrictPt3, Bool.and_eq_true] at h
    have hnd_bt := nodup_of_checkStrictPt3 (b :: t) h.2
    let plt (u v : Pt3) : Bool :=
      u.x < v.x || (u.x == v.x && (u.y < v.y || (u.y == v.y && u.z < v.z)))
    have hplt_trans : ∀ u v w, plt u v = true → plt v w = true → plt u w = true := by
      intro u v w h1 h2
      simp only [plt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
      omega
    have hplt_irrefl : ∀ u, plt u u = false := by intro u; simp [plt]
    have hlt_all : ∀ u v rs, plt u v = true → checkStrictPt3 (v :: rs) = true →
        ∀ x ∈ v :: rs, plt u x = true := by
      intro u v rs huv hss
      induction rs generalizing v with
      | nil => intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ huv
      | cons w ws ih =>
        simp only [checkStrictPt3, Bool.and_eq_true] at hss
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact huv
        · exact ih w (hplt_trans u v w huv hss.1) hss.2 x hx'
    refine List.nodup_cons.mpr ⟨?_, hnd_bt⟩
    intro ha
    have := hlt_all a b t h.1 h.2 a ha
    rw [hplt_irrefl] at this
    exact Bool.false_ne_true this

private theorem collinear3_swap12 {a b c : Pt3} (h : collinear3 a b c) : collinear3 b a c := by
  simp only [collinear3, cross3, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨by grind, by grind, by grind⟩

private theorem collinear3_swap23 {a b c : Pt3} (h : collinear3 a b c) : collinear3 a c b := by
  simp only [collinear3, cross3, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  exact ⟨by grind, by grind, by grind⟩

theorem noCollinear_ordered_of_checkAllPairs : ∀ {S : List Pt3},
    S.Nodup → checkAllPairs S = true →
    ∀ p1 ∈ S, ∀ p2 ∈ S, ∀ p3 ∈ S, p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 → ¬ collinear3 p1 p2 p3
  | [], _, _ => fun _ h1 => by cases h1
  | p :: rest, hnd, hchk => by
    simp only [checkAllPairs, Bool.and_eq_true] at hchk
    have hnd_p := List.nodup_cons.mp hnd
    have hdir_nd := nodup_map_of_checkAnchor hchk.1
    have hrest := noCollinear_ordered_of_checkAllPairs hnd_p.2 hchk.2
    have hhead : ∀ q ∈ rest, ∀ r ∈ rest, q ≠ r → ¬ collinear3 p q r := by
      intro q hq r hr hqr hcol
      have hpq : p ≠ q := fun heq => hnd_p.1 (heq ▸ hq)
      have hpr : p ≠ r := fun heq => hnd_p.1 (heq ▸ hr)
      have hdeq : canonDir p q = canonDir p r := canonDir_eq_of_collinear hpq hpr hcol
      have hninj : ∀ (L : List Pt3), (L.map (canonDir p)).Nodup →
          ∀ x ∈ L, ∀ y ∈ L, canonDir p x = canonDir p y → x = y := by
        intro L
        induction L with
        | nil => intro _ _ hx; cases hx
        | cons a t ih =>
          intro hL x hx y hy hxy
          have hL' := List.nodup_cons.mp hL
          rcases List.mem_cons.mp hx with rfl | hx' <;>
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exfalso; apply hL'.1; rw [hxy]; exact List.mem_map_of_mem (f := canonDir p) hy'
          · exfalso; apply hL'.1; rw [← hxy]; exact List.mem_map_of_mem (f := canonDir p) hx'
          · exact ih hL'.2 x hx' y hy' hxy
      exact hqr (hninj rest hdir_nd q hq r hr hdeq)
    intro p1 hp1 p2 hp2 p3 hp3 h12 h13 h23 hcol
    rcases List.mem_cons.mp hp1 with rfl | hp1' <;>
    rcases List.mem_cons.mp hp2 with rfl | hp2' <;>
    rcases List.mem_cons.mp hp3 with rfl | hp3'
    · exact h12 rfl
    · exact h12 rfl
    · exact h13 rfl
    · exact hhead p2 hp2' p3 hp3' h23 hcol
    · exact h23 rfl
    · exact hhead p1 hp1' p3 hp3' h13 (collinear3_swap12 hcol)
    · exact hhead p1 hp1' p2 hp2' h12 (collinear3_swap12 (collinear3_swap23 hcol))
    · exact hrest p1 hp1' p2 hp2' p3 hp3' h12 h13 h23 hcol

/-- Soundness theorem for verifying lower-bound & sharpness witnesses in Lean 4. -/
theorem noThreeInLine_of_checks {n : Nat} {S : List Pt3}
    (hgrid : checkInGrid n S = true)
    (hsorted : checkStrictPt3 S = true)
    (hpairs : checkAllPairs S = true) :
    NoThreeInLine n S := by
  have hnd := nodup_of_checkStrictPt3 S hsorted
  refine ⟨hnd, ?_, noCollinear_ordered_of_checkAllPairs hnd hpairs⟩
  intro p hp
  have := List.all_eq_true.mp hgrid p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

end A399138
