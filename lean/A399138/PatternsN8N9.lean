-- Exact forbidden-pattern proofs for n = 8 and n = 9 inside Lean 4.
-- Completeness of `layers8` (380 layers, OEIS A000755(8)) and `layers9` (368 layers, OEIS A000755(9))
-- is certified externally via Kissat 4.0.5 SAT UNSAT proofs (see `upper_bounds/completeness_cert.json`).
--
-- Soundness of the fast 128-bit mask checker is proved from exact integer arithmetic (`Defs.lean`)
-- using pure standard Lean 4 axioms (no `bv_decide`, ZERO `sorry`).
-- Finite layer-tuple loops use `native_decide` (disclosed in `Audit.lean` and `PROVENANCE.md`).

import A399138.Defs
import A399138.SubsetCover

set_option maxRecDepth 4096

namespace A399138

def CompleteFullLayers (n : Nat) (layers : Array (List Pt2)) : Prop :=
  ∀ L : List Pt2, IsFullLayer n L → ∃ L' ∈ layers.toList, ∀ p : Pt2, p ∈ L ↔ p ∈ L'

structure Mask128 where
  lo : UInt64
  hi : UInt64
  deriving Repr, DecidableEq, Inhabited

def maskEmpty : Mask128 := ⟨0, 0⟩

def maskSet (m : Mask128) (idx : Nat) : Mask128 :=
  if idx < 64 then
    ⟨m.lo ||| (1 <<< idx.toUInt64), m.hi⟩
  else
    ⟨m.lo, m.hi ||| (1 <<< (idx - 64).toUInt64)⟩

def maskTest (m : Mask128) (idx : Nat) : Bool :=
  if idx < 64 then
    ((m.lo >>> idx.toUInt64) &&& 1) == 1
  else
    ((m.hi >>> (idx - 64).toUInt64) &&& 1) == 1

def maskOr (a b : Mask128) : Mask128 :=
  ⟨a.lo ||| b.lo, a.hi ||| b.hi⟩

def maskDisjoint (a b : Mask128) : Bool :=
  ((a.lo &&& b.lo) == 0) && ((a.hi &&& b.hi) == 0)

def layerToMask (n : Nat) (L : List Pt2) : Mask128 :=
  L.foldl (fun m p => maskSet m (p.r * n + p.c)) maskEmpty

def forbidMidMask (n a b : Nat) (L0 L2 : List Pt2) : Mask128 :=
  let s := a + b
  L0.foldl (fun m0 p0 =>
    let br0 := b * p0.r
    let bc0 := b * p0.c
    L2.foldl (fun m1 p2 =>
      let nr := br0 + a * p2.r
      let nc := bc0 + a * p2.c
      if nr % s == 0 && nc % s == 0 then
        maskSet m1 ((nr / s) * n + (nc / s))
      else m1) m0) maskEmpty

def forbidTopMask (n a b : Nat) (L0 L1 : List Pt2) : Mask128 :=
  let s := a + b
  L0.foldl (fun m0 p0 =>
    let br0 := b * p0.r
    let bc0 := b * p0.c
    L1.foldl (fun m1 p1 =>
      let sr := s * p1.r
      let sc := s * p1.c
      if sr ≥ br0 && sc ≥ bc0 then
        let nr := sr - br0
        let nc := sc - bc0
        if nr < a * n && nc < a * n && nr % a == 0 && nc % a == 0 then
          maskSet m1 ((nr / a) * n + (nc / a))
        else m1
      else m1) m0) maskEmpty

def rowsFeasible2 (n : Nat) (forb : Mask128) : Bool :=
  (List.range n).all (fun r =>
    let free := (List.range n).foldl (fun acc c => if maskTest forb (r * n + c) then acc else acc + 1) 0
    free ≥ 2)

/-! ### Pure standard-axiom bit-level soundness lemmas for `Mask128` -/

private theorem u64_test_eq_testBit (x : UInt64) (k : Nat) (hk : k < 64) :
    (((x >>> k.toUInt64) &&& 1) == 1) = x.toNat.testBit k := by
  have hk_mod : k % 64 = k := Nat.mod_eq_of_lt hk
  have hto : k.toUInt64.toNat = k :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hnat : ((x >>> k.toUInt64) &&& 1).toNat = (x.toNat >>> k) &&& 1 := by
    simp [UInt64.toNat_and, UInt64.toNat_shiftRight, hto, hk_mod]
  have heq : (((x >>> k.toUInt64) &&& 1) == 1) = (((x.toNat >>> k) &&& 1) == 1) := by
    by_cases h : (x >>> k.toUInt64) &&& 1 = 1
    · have h' : (x.toNat >>> k) &&& 1 = 1 := by rw [← hnat, h]; rfl
      simp [h, h']
    · have h' : (x.toNat >>> k) &&& 1 ≠ 1 := by
        intro hc; apply h; apply UInt64.toNat_inj.mp; rw [hnat, hc]; rfl
      have hb1 : (((x >>> k.toUInt64) &&& 1) == 1) = false := beq_eq_false_iff_ne.mpr h
      have hb2 : (((x.toNat >>> k) &&& 1) == 1) = false := beq_eq_false_iff_ne.mpr h'
      rw [hb1, hb2]
  rw [heq, Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  cases h : x.toNat / 2 ^ k % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm; simp

private theorem u64_set_testBit (x : UInt64) (i j : Nat) (hi : i < 64) :
    (x ||| (1 <<< i.toUInt64)).toNat.testBit j = (x.toNat.testBit j || decide (j = i)) := by
  have hto : i.toUInt64.toNat = i :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hmod : i % 64 = i := Nat.mod_eq_of_lt hi
  have hpow : (1 <<< i) < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hi
  rw [UInt64.toNat_or, Nat.testBit_or, UInt64.toNat_shiftLeft, hto, hmod]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt hpow, Nat.testBit_shiftLeft]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]
    by_cases hge : i ≤ j
    · have hsub : j - i ≠ 0 := by omega
      simp [hge, Nat.testBit_one_eq_true_iff_self_eq_zero, hsub]
    · simp [hge]

private theorem u64_bit_set_self (x : UInt64) (k : Nat) (hk : k < 64) :
    (((x ||| (1 <<< k.toUInt64)) >>> k.toUInt64) &&& 1) == 1 := by
  rw [u64_test_eq_testBit _ k hk, u64_set_testBit x k k hk]; simp

private theorem u64_bit_set_mono (x : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64)
    (ht : (((x >>> j.toUInt64) &&& 1) == 1) = true) :
    (((x ||| (1 <<< i.toUInt64)) >>> j.toUInt64) &&& 1) == 1 := by
  rw [u64_test_eq_testBit _ j hj] at ht ⊢
  rw [u64_set_testBit x i j hi, ht]; rfl

private theorem u64_bit_or_left (x y : UInt64) (j : Nat) (hj : j < 64)
    (ht : (((x >>> j.toUInt64) &&& 1) == 1) = true) :
    ((((x ||| y) >>> j.toUInt64) &&& 1) == 1) = true := by
  rw [u64_test_eq_testBit _ j hj] at ht ⊢
  rw [UInt64.toNat_or, Nat.testBit_or, ht]; rfl

private theorem u64_bit_or_right (x y : UInt64) (j : Nat) (hj : j < 64)
    (ht : (((y >>> j.toUInt64) &&& 1) == 1) = true) :
    ((((x ||| y) >>> j.toUInt64) &&& 1) == 1) = true := by
  rw [u64_test_eq_testBit _ j hj] at ht ⊢
  rw [UInt64.toNat_or, Nat.testBit_or, ht, Bool.or_true]

private theorem u64_set_test_other (x : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) (hne : j ≠ i) :
    ((((x ||| (1 <<< i.toUInt64)) >>> j.toUInt64) &&& 1) == 1) =
    (((x >>> j.toUInt64) &&& 1) == 1) := by
  rw [u64_test_eq_testBit _ j hj, u64_test_eq_testBit _ j hj, u64_set_testBit x i j hi]
  simp [hne]

private theorem u64_and_zero_of_no_common (x y : UInt64)
    (h : ∀ j, j < 64 → x.toNat.testBit j = true → y.toNat.testBit j = false) :
    ((x &&& y) == 0) = true := by
  apply beq_iff_eq.mpr
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [UInt64.toNat_and, Nat.testBit_and]
    cases hx : x.toNat.testBit j
    · simp
    · simp [h j hj hx]
  · have hlt : (x &&& y).toNat < 2 ^ 64 := (x &&& y).toBitVec.isLt
    have hge : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hge)]
    simp

private theorem u64_and_zero_set (x y : UInt64) (k : Nat) (hk : k < 64)
    (h0 : ((x &&& y) == 0) = true)
    (hy : (((y >>> k.toUInt64) &&& 1) == 1) = false) :
    (((x ||| (1 <<< k.toUInt64)) &&& y) == 0) = true := by
  have hx0 : x &&& y = 0 := beq_iff_eq.mp h0
  rw [u64_test_eq_testBit _ k hk] at hy
  apply u64_and_zero_of_no_common
  intro j hj hbit
  rw [u64_set_testBit x k j hk] at hbit
  by_cases hjk : j = k
  · subst hjk; exact hy
  · simp [hjk] at hbit
    have : (x &&& y).toNat.testBit j = false := by rw [hx0]; simp
    rw [UInt64.toNat_and, Nat.testBit_and, hbit] at this
    simpa using this

theorem maskSet_test_self (m : Mask128) (idx : Nat) (h : idx < 128) :
    maskTest (maskSet m idx) idx = true := by
  unfold maskSet maskTest
  by_cases h64 : idx < 64
  · simp only [h64, ↓reduceIte]; exact u64_bit_set_self m.lo idx h64
  · simp only [h64, ↓reduceIte]; exact u64_bit_set_self m.hi (idx - 64) (by omega)

theorem maskSet_test_mono (m : Mask128) (i j : Nat) (hi : i < 128) (hj : j < 128)
    (ht : maskTest m j = true) :
    maskTest (maskSet m i) j = true := by
  unfold maskSet maskTest at *
  by_cases hi64 : i < 64
  · by_cases hj64 : j < 64
    · simp only [hi64, hj64, ↓reduceIte] at ht ⊢
      exact u64_bit_set_mono m.lo i j hi64 hj64 ht
    · simp only [hi64, hj64, ↓reduceIte] at ht ⊢
      exact ht
  · by_cases hj64 : j < 64
    · simp only [hi64, hj64, ↓reduceIte] at ht ⊢
      exact ht
    · simp only [hi64, hj64, ↓reduceIte] at ht ⊢
      exact u64_bit_set_mono m.hi (i - 64) (j - 64) (by omega) (by omega) ht

theorem maskTest_set_iff (m : Mask128) (i j : Nat) (hi : i < 128) (hj : j < 128) :
    maskTest (maskSet m i) j = (maskTest m j || decide (j = i)) := by
  by_cases heq : j = i
  · subst heq; simp [maskSet_test_self m j hj]
  · simp only [heq, decide_false, Bool.or_false]
    unfold maskSet maskTest
    by_cases hi64 : i < 64
    · by_cases hj64 : j < 64
      · simp only [hi64, hj64, ↓reduceIte]
        exact u64_set_test_other m.lo i j hi64 hj64 heq
      · simp only [hi64, hj64, ↓reduceIte]
    · by_cases hj64 : j < 64
      · simp only [hi64, hj64, ↓reduceIte]
      · simp only [hi64, hj64, ↓reduceIte]
        exact u64_set_test_other m.hi (i - 64) (j - 64) (by omega) (by omega) (by omega)

theorem maskTest_or_iff (a b : Mask128) (j : Nat) (hj : j < 128) :
    maskTest (maskOr a b) j = (maskTest a j || maskTest b j) := by
  unfold maskOr maskTest
  by_cases hj64 : j < 64 <;> simp only [hj64, ↓reduceIte]
  · rw [u64_test_eq_testBit _ j hj64, u64_test_eq_testBit _ j hj64, u64_test_eq_testBit _ j hj64,
        UInt64.toNat_or, Nat.testBit_or]
  · have hsub : j - 64 < 64 := by omega
    rw [u64_test_eq_testBit _ (j - 64) hsub, u64_test_eq_testBit _ (j - 64) hsub,
        u64_test_eq_testBit _ (j - 64) hsub, UInt64.toNat_or, Nat.testBit_or]

theorem maskDisjoint_set (m forb : Mask128) (idx : Nat) (hidx : idx < 128)
    (hd : maskDisjoint m forb = true) (hf : maskTest forb idx = false) :
    maskDisjoint (maskSet m idx) forb = true := by
  unfold maskDisjoint maskSet maskTest at *
  simp only [Bool.and_eq_true] at hd ⊢
  by_cases h64 : idx < 64 <;> simp only [h64, ↓reduceIte] at hf ⊢
  · exact ⟨u64_and_zero_set m.lo forb.lo idx h64 hd.1 hf, hd.2⟩
  · exact ⟨hd.1, u64_and_zero_set m.hi forb.hi (idx - 64) (by omega) hd.2 hf⟩

theorem maskTest_empty (j : Nat) : maskTest maskEmpty j = false := by
  unfold maskTest maskEmpty
  by_cases h64 : j < 64 <;> simp [h64]

theorem idx_lt_128_of_grid {n : Nat} {p : Pt2} (hn : n * n ≤ 128) (hp : inGrid2 n p) :
    p.r * n + p.c < 128 := by
  have h1 : p.r + 1 ≤ n := hp.1
  have h2 := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  have := hp.2
  omega

theorem grid_idx_eq {n : Nat} {p q : Pt2} (hp : inGrid2 n p) (hq : inGrid2 n q)
    (heq : p.r * n + p.c = q.r * n + q.c) : p = q := by
  have hdiv : (p.r * n + p.c) / n = (q.r * n + q.c) / n := congrArg (· / n) heq
  have hmod : (p.r * n + p.c) % n = (q.r * n + q.c) % n := congrArg (· % n) heq
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hp.2
  rw [Nat.mul_comm p.r n, Nat.mul_comm q.r n] at hdiv hmod
  rw [Nat.mul_add_div hn_pos, Nat.mul_add_div hn_pos,
      Nat.div_eq_of_lt hp.2, Nat.div_eq_of_lt hq.2] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at hmod
  cases p; cases q; simp_all

theorem maskDisjoint_layerToMask_of_no_hit {n : Nat} {L : List Pt2} {forb : Mask128}
    (hn : n * n ≤ 128) (hgrid : ∀ p ∈ L, inGrid2 n p)
    (hno : ∀ p ∈ L, maskTest forb (p.r * n + p.c) = false) :
    maskDisjoint (layerToMask n L) forb = true := by
  unfold layerToMask
  have aux : ∀ (K : List Pt2) (m : Mask128),
      (∀ p ∈ K, inGrid2 n p) →
      (∀ p ∈ K, maskTest forb (p.r * n + p.c) = false) →
      maskDisjoint m forb = true →
      maskDisjoint (K.foldl (fun acc p => maskSet acc (p.r * n + p.c)) m) forb = true := by
    intro K
    induction K with
    | nil => intro m _ _ hd; exact hd
    | cons p ps ih =>
      intro m hg hk hd
      simp only [List.foldl_cons]
      exact ih _ (fun q hq => hg q (by simp [hq])) (fun q hq => hk q (by simp [hq]))
        (maskDisjoint_set m forb _ (idx_lt_128_of_grid hn (hg p (by simp))) hd (hk p (by simp)))
  exact aux L maskEmpty hgrid hno (by simp [maskDisjoint, maskEmpty, UInt64.zero_and])

theorem forbidMidMask_spec {n a b : Nat} {L0 L2 : List Pt2} {j : Nat}
    (hn : n * n ≤ 128) (ha : 0 < a) (hb : 0 < b)
    (h0 : ∀ p ∈ L0, inGrid2 n p) (h2 : ∀ p ∈ L2, inGrid2 n p)
    (hj : j < 128)
    (ht : maskTest (forbidMidMask n a b L0 L2) j = true) :
    ∃ p0 ∈ L0, ∃ p2 ∈ L2,
      (b * p0.r + a * p2.r) % (a + b) = 0 ∧
      (b * p0.c + a * p2.c) % (a + b) = 0 ∧
      ((b * p0.r + a * p2.r) / (a + b)) * n + ((b * p0.c + a * p2.c) / (a + b)) = j := by
  have hs_pos : 0 < a + b := by omega
  have hmid_bound : ∀ p0 ∈ L0, ∀ p2 ∈ L2,
      ((b * p0.r + a * p2.r) / (a + b)) * n + ((b * p0.c + a * p2.c) / (a + b)) < 128 := by
    intro p0 hp0 p2 hp2
    have hr_lt : (b * p0.r + a * p2.r) / (a + b) < n := by
      have h1 : b * p0.r < b * n := Nat.mul_lt_mul_of_pos_left (h0 p0 hp0).1 hb
      have h2 : a * p2.r < a * n := Nat.mul_lt_mul_of_pos_left (h2 p2 hp2).1 ha
      have : b * p0.r + a * p2.r < (a + b) * n := by rw [Nat.add_mul]; omega
      exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [Nat.mul_comm n]; exact this)
    have hc_lt : (b * p0.c + a * p2.c) / (a + b) < n := by
      have h1 : b * p0.c < b * n := Nat.mul_lt_mul_of_pos_left (h0 p0 hp0).2 hb
      have h2 : a * p2.c < a * n := Nat.mul_lt_mul_of_pos_left (h2 p2 hp2).2 ha
      have : b * p0.c + a * p2.c < (a + b) * n := by rw [Nat.add_mul]; omega
      exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [Nat.mul_comm n]; exact this)
    exact idx_lt_128_of_grid (p := ⟨(b * p0.r + a * p2.r) / (a + b), (b * p0.c + a * p2.c) / (a + b)⟩) hn ⟨hr_lt, hc_lt⟩
  let step2 (q0 q2 : Pt2) (m1 : Mask128) : Mask128 :=
    if (b * q0.r + a * q2.r) % (a + b) == 0 && (b * q0.c + a * q2.c) % (a + b) == 0 then
      maskSet m1 (((b * q0.r + a * q2.r) / (a + b)) * n + ((b * q0.c + a * q2.c) / (a + b)))
    else m1
  have hinner : ∀ (q0 : Pt2), q0 ∈ L0 → ∀ (K : List Pt2) (m : Mask128),
      (∀ q2 ∈ K, q2 ∈ L2) →
      maskTest (K.foldl (fun m1 q2 => step2 q0 q2 m1) m) j = true →
      maskTest m j = true ∨ ∃ p2 ∈ K,
        (b * q0.r + a * p2.r) % (a + b) = 0 ∧
        (b * q0.c + a * p2.c) % (a + b) = 0 ∧
        ((b * q0.r + a * p2.r) / (a + b)) * n + ((b * q0.c + a * p2.c) / (a + b)) = j := by
    intro q0 hq0 K
    induction K with
    | nil => intro m _ h; exact Or.inl h
    | cons q2 qs ih =>
      intro m hsub h
      simp only [List.foldl_cons] at h
      rcases ih (step2 q0 q2 m) (fun x hx => hsub x (by simp [hx])) h with hm | ⟨p2, hp2, rest⟩
      · unfold step2 at hm
        by_cases hdiv : (b * q0.r + a * q2.r) % (a + b) = 0 ∧ (b * q0.c + a * q2.c) % (a + b) = 0
        · simp only [hdiv.1, hdiv.2, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hm
          rw [maskTest_set_iff m _ j (hmid_bound q0 hq0 q2 (hsub q2 (by simp))) hj] at hm
          rcases Bool.or_eq_true _ _ |>.mp hm with hmj | heq
          · exact Or.inl hmj
          · exact Or.inr ⟨q2, by simp, hdiv.1, hdiv.2, (of_decide_eq_true heq).symm⟩
        · have hf : ((b * q0.r + a * q2.r) % (a + b) == 0 && (b * q0.c + a * q2.c) % (a + b) == 0) = false := by
            cases h1 : (b * q0.r + a * q2.r) % (a + b) == 0 <;>
            cases h2 : (b * q0.c + a * q2.c) % (a + b) == 0
            · rfl
            · rfl
            · rfl
            · exfalso; exact hdiv ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hm
          exact Or.inl hm
      · exact Or.inr ⟨p2, by simp [hp2], rest⟩
  have houter : ∀ (K : List Pt2) (m : Mask128),
      (∀ q0 ∈ K, q0 ∈ L0) →
      maskTest (K.foldl (fun m0 q0 => L2.foldl (fun m1 q2 => step2 q0 q2 m1) m0) m) j = true →
      maskTest m j = true ∨ ∃ p0 ∈ K, ∃ p2 ∈ L2,
        (b * p0.r + a * p2.r) % (a + b) = 0 ∧
        (b * p0.c + a * p2.c) % (a + b) = 0 ∧
        ((b * p0.r + a * p2.r) / (a + b)) * n + ((b * p0.c + a * p2.c) / (a + b)) = j := by
    intro K
    induction K with
    | nil => intro m _ h; exact Or.inl h
    | cons q0 qs ih =>
      intro m hsub h
      simp only [List.foldl_cons] at h
      rcases ih _ (fun x hx => hsub x (by simp [hx])) h with hm | ⟨p0, hp0, p2, hp2, rest⟩
      · rcases hinner q0 (hsub q0 (by simp)) L2 m (fun _ hx => hx) hm with hm0 | ⟨p2, hp2, rest⟩
        · exact Or.inl hm0
        · exact Or.inr ⟨q0, by simp, p2, hp2, rest⟩
      · exact Or.inr ⟨p0, by simp [hp0], p2, hp2, rest⟩
  rcases houter L0 maskEmpty (fun _ hx => hx) ht with hbad | res
  · rw [maskTest_empty] at hbad; exact absurd hbad Bool.false_ne_true
  · exact res

theorem forbidTopMask_spec {n a b : Nat} {L0 L1 : List Pt2} {j : Nat}
    (hn : n * n ≤ 128) (ha : 0 < a) (hj : j < 128)
    (ht : maskTest (forbidTopMask n a b L0 L1) j = true) :
    ∃ p0 ∈ L0, ∃ p1 ∈ L1, ∃ p2 : Pt2,
      inGrid2 n p2 ∧ p2.r * n + p2.c = j ∧ tripleCompat2D a b p0 p1 p2 := by
  let step2 (q0 q1 : Pt2) (m1 : Mask128) : Mask128 :=
    if (a + b) * q1.r ≥ b * q0.r && (a + b) * q1.c ≥ b * q0.c then
      let nr := (a + b) * q1.r - b * q0.r
      let nc := (a + b) * q1.c - b * q0.c
      if nr < a * n && nc < a * n && nr % a == 0 && nc % a == 0 then
        maskSet m1 ((nr / a) * n + (nc / a))
      else m1
    else m1
  have hinner : ∀ (q0 : Pt2) (K : List Pt2) (m : Mask128),
      maskTest (K.foldl (fun m1 q1 => step2 q0 q1 m1) m) j = true →
      maskTest m j = true ∨ ∃ p1 ∈ K, ∃ p2 : Pt2,
        inGrid2 n p2 ∧ p2.r * n + p2.c = j ∧ tripleCompat2D a b q0 p1 p2 := by
    intro q0 K
    induction K with
    | nil => intro m h; exact Or.inl h
    | cons q1 qs ih =>
      intro m h
      simp only [List.foldl_cons] at h
      rcases ih (step2 q0 q1 m) h with hm | ⟨p1, hp1, p2, rest⟩
      · unfold step2 at hm
        by_cases hge : (a + b) * q1.r ≥ b * q0.r ∧ (a + b) * q1.c ≥ b * q0.c
        · simp only [hge.1, hge.2, decide_true, Bool.and_self, ↓reduceIte] at hm
          let nr := (a + b) * q1.r - b * q0.r
          let nc := (a + b) * q1.c - b * q0.c
          by_cases hc : nr < a * n ∧ nc < a * n ∧ nr % a = 0 ∧ nc % a = 0
          · have hm1 : maskTest (maskSet m ((nr / a) * n + (nc / a))) j = true := by
              have hbool : (decide (nr < a * n) && decide (nc < a * n) && (nr % a == 0) && (nc % a == 0)) = true := by
                simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
              change maskTest (if (decide (nr < a * n) && decide (nc < a * n) && (nr % a == 0) && (nc % a == 0)) = true
                then maskSet m ((nr / a) * n + (nc / a)) else m) j = true at hm
              simpa [hbool] using hm
            have hr_lt : nr / a < n := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm n]; exact hc.1)
            have hc_lt : nc / a < n := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm n]; exact hc.2.1)
            have hidx : (nr / a) * n + (nc / a) < 128 := idx_lt_128_of_grid (p := ⟨nr / a, nc / a⟩) hn ⟨hr_lt, hc_lt⟩
            rw [maskTest_set_iff m _ j hidx hj] at hm1
            rcases Bool.or_eq_true _ _ |>.mp hm1 with hmj | heq
            · exact Or.inl hmj
            · refine Or.inr ⟨q1, by simp, ⟨nr / a, nc / a⟩, ⟨hr_lt, hc_lt⟩, (of_decide_eq_true heq).symm, ?_, ?_⟩
              · have hmul : a * (nr / a) = nr := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2.2.1)
                dsimp only
                exact_mod_cast (show b * q0.r + a * (nr / a) = (a + b) * q1.r by rw [hmul]; dsimp only [nr]; have := hge.1; omega)
              · have hmul : a * (nc / a) = nc := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hc.2.2.2)
                dsimp only
                exact_mod_cast (show b * q0.c + a * (nc / a) = (a + b) * q1.c by rw [hmul]; dsimp only [nc]; have := hge.2; omega)
          · have hnot : ¬(((nr < a * n ∧ nc < a * n) ∧ nr % a = 0) ∧ nc % a = 0) := by
              rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact hc ⟨h1, h2, h3, h4⟩
            have hm' : maskTest m j = true := by
              simpa [nr, nc, hnot] using hm
            exact Or.inl hm'
        · have hm' : maskTest m j = true := by
            by_cases h1 : (a + b) * q1.r ≥ b * q0.r
            · have h2 : ¬((a + b) * q1.c ≥ b * q0.c) := fun h2 => hge ⟨h1, h2⟩
              simpa [h1, h2] using hm
            · simpa [h1] using hm
          exact Or.inl hm'
      · exact Or.inr ⟨p1, by simp [hp1], p2, rest⟩
  have houter : ∀ (K : List Pt2) (m : Mask128),
      maskTest (K.foldl (fun m0 q0 => L1.foldl (fun m1 q1 => step2 q0 q1 m1) m0) m) j = true →
      maskTest m j = true ∨ ∃ p0 ∈ K, ∃ p1 ∈ L1, ∃ p2 : Pt2,
        inGrid2 n p2 ∧ p2.r * n + p2.c = j ∧ tripleCompat2D a b p0 p1 p2 := by
    intro K
    induction K with
    | nil => intro m h; exact Or.inl h
    | cons q0 qs ih =>
      intro m h
      simp only [List.foldl_cons] at h
      rcases ih _ h with hm | ⟨p0, hp0, rest⟩
      · rcases hinner q0 L1 m hm with hm0 | ⟨p1, hp1, rest⟩
        · exact Or.inl hm0
        · exact Or.inr ⟨q0, by simp, p1, hp1, rest⟩
      · exact Or.inr ⟨p0, by simp [hp0], rest⟩
  rcases houter L0 maskEmpty ht with hbad | res
  · rw [maskTest_empty] at hbad; exact absurd hbad Bool.false_ne_true
  · exact res

private theorem no_hit_mid_of_compat {n a b : Nat} {L0 L1 L2 : List Pt2}
    (hn : n * n ≤ 128) (ha : 0 < a) (hb : 0 < b)
    (h0 : ∀ p ∈ L0, inGrid2 n p) (h1 : ∀ p ∈ L1, inGrid2 n p) (h2 : ∀ p ∈ L2, inGrid2 n p)
    (hcompat : ∀ p0 ∈ L0, ∀ p1 ∈ L1, ∀ p2 ∈ L2, ¬ tripleCompat2D a b p0 p1 p2) :
    ∀ p1 ∈ L1, maskTest (forbidMidMask n a b L0 L2) (p1.r * n + p1.c) = false := by
  intro p1 hp1
  cases ht : maskTest (forbidMidMask n a b L0 L2) (p1.r * n + p1.c)
  · rfl
  · exfalso
    have hs_pos : 0 < a + b := by omega
    rcases forbidMidMask_spec hn ha hb h0 h2 (idx_lt_128_of_grid hn (h1 p1 hp1)) ht with
      ⟨p0, hp0, p2, hp2, hmr, hmc, hidx⟩
    have hr_lt : (b * p0.r + a * p2.r) / (a + b) < n := by
      have h1' : b * p0.r < b * n := Nat.mul_lt_mul_of_pos_left (h0 p0 hp0).1 hb
      have h2' : a * p2.r < a * n := Nat.mul_lt_mul_of_pos_left (h2 p2 hp2).1 ha
      exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [Nat.mul_comm n, Nat.add_mul]; omega)
    have hc_lt : (b * p0.c + a * p2.c) / (a + b) < n := by
      have h1' : b * p0.c < b * n := Nat.mul_lt_mul_of_pos_left (h0 p0 hp0).2 hb
      have h2' : a * p2.c < a * n := Nat.mul_lt_mul_of_pos_left (h2 p2 hp2).2 ha
      exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by rw [Nat.mul_comm n, Nat.add_mul]; omega)
    have hp1_eq : Pt2.mk ((b * p0.r + a * p2.r) / (a + b)) ((b * p0.c + a * p2.c) / (a + b)) = p1 :=
      grid_idx_eq ⟨hr_lt, hc_lt⟩ (h1 p1 hp1) hidx
    apply hcompat p0 hp0 p1 hp1 p2 hp2
    have hpr : (b * p0.r + a * p2.r) / (a + b) = p1.r := congrArg Pt2.r hp1_eq
    have hpc : (b * p0.c + a * p2.c) / (a + b) = p1.c := congrArg Pt2.c hp1_eq
    constructor
    · have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmr)
      rw [hpr] at this; exact_mod_cast this.symm
    · have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmc)
      rw [hpc] at this; exact_mod_cast this.symm

private theorem no_hit_top_of_compat {n a b : Nat} {L0 L1 L2 : List Pt2}
    (hn : n * n ≤ 128) (ha : 0 < a)
    (h2 : ∀ p ∈ L2, inGrid2 n p)
    (hcompat : ∀ p0 ∈ L0, ∀ p1 ∈ L1, ∀ p2 ∈ L2, ¬ tripleCompat2D a b p0 p1 p2) :
    ∀ p2 ∈ L2, maskTest (forbidTopMask n a b L0 L1) (p2.r * n + p2.c) = false := by
  intro p2 hp2
  cases ht : maskTest (forbidTopMask n a b L0 L1) (p2.r * n + p2.c)
  · rfl
  · exfalso
    rcases forbidTopMask_spec hn ha (idx_lt_128_of_grid hn (h2 p2 hp2)) ht with
      ⟨p0, hp0, p1, hp1, p2', hp2'g, hidx, hc⟩
    have heq : p2' = p2 := grid_idx_eq hp2'g (h2 p2 hp2) hidx
    subst p2'
    exact hcompat p0 hp0 p1 hp1 p2 hp2 hc

private theorem tripleCompat2D_symm {a b : Nat} {p0 p1 p2 : Pt2} :
    tripleCompat2D a b p0 p1 p2 ↔ tripleCompat2D b a p2 p1 p0 := by
  unfold tripleCompat2D
  rw [Nat.add_comm b a]
  constructor <;> (intro ⟨h1, h2⟩; constructor <;> omega)

private theorem no_hit_bot_of_compat {n a b : Nat} {L0 L1 L2 : List Pt2}
    (hn : n * n ≤ 128) (hb : 0 < b)
    (h0 : ∀ p ∈ L0, inGrid2 n p)
    (hcompat : ∀ p0 ∈ L0, ∀ p1 ∈ L1, ∀ p2 ∈ L2, ¬ tripleCompat2D a b p0 p1 p2) :
    ∀ p0 ∈ L0, maskTest (forbidTopMask n b a L2 L1) (p0.r * n + p0.c) = false :=
  no_hit_top_of_compat hn hb h0 (fun p2 hp2 p1 hp1 p0 hp0 hc =>
    hcompat p0 hp0 p1 hp1 p2 hp2 (tripleCompat2D_symm.mpr hc))

theorem rows_ge2_of_isFullLayer {n : Nat} {L : List Pt2}
    (hL : IsFullLayer n L) (r : Nat) (hr : r < n) :
    (L.filter (fun p => p.r == r)).length ≥ 2 := by
  have hsum := sum_filter_range L Pt2.r n (fun p hp => (hL.2.2.1 p hp).1)
  have hrow_le : ∀ r', (L.filter (fun p => p.r == r')).length ≤ 2 := by
    intro r'
    have hnd := nodup_filter (fun p => p.r == r') hL.2.1
    match hrow : L.filter (fun p => p.r == r') with
    | [] => simp [hrow]
    | [_] => simp [hrow]
    | [_, _] => simp [hrow]
    | p1 :: p2 :: p3 :: _ =>
      exfalso; rw [hrow] at hnd
      have hm1 : p1 ∈ L.filter (fun p => p.r == r') := by simp [hrow]
      have hm2 : p2 ∈ L.filter (fun p => p.r == r') := by simp [hrow]
      have hm3 : p3 ∈ L.filter (fun p => p.r == r') := by simp [hrow]
      simp only [List.mem_filter, beq_iff_eq] at hm1 hm2 hm3
      have h1 := List.nodup_cons.mp hnd
      have h2 := List.nodup_cons.mp h1.2
      apply hL.2.2.2 p1 hm1.1 p2 hm2.1 p3 hm3.1
        (fun h => h1.1 (by simp [h])) (fun h => h1.1 (by simp [h])) (fun h => h2.1 (by simp [h]))
      simp [collinear2, cross2, hm1.2, hm2.2, hm3.2]
  have hbound : ((List.range n).map (fun r' =>
      if r' == r then (L.filter (fun p => p.r == r)).length + (2 - (L.filter (fun p => p.r == r)).length)
      else (L.filter (fun p => p.r == r')).length)).sum ≤ ((List.range n).map (fun _ => 2)).sum := by
    apply sum_map_le_sum_map
    intro r' _
    by_cases heq : r' = r
    · subst heq; simp; have := hrow_le r'; omega
    · simp [heq]; exact hrow_le r'
  rw [sum_const_mul, List.length_range] at hbound
  have heq_sum : ∀ (R : List Nat), r ∈ R → R.Nodup →
      (R.map (fun r' => if r' == r then (L.filter (fun p => p.r == r)).length + (2 - (L.filter (fun p => p.r == r)).length)
        else (L.filter (fun p => p.r == r')).length)).sum =
      (R.map (fun r' => (L.filter (fun p => p.r == r')).length)).sum + (2 - (L.filter (fun p => p.r == r)).length) := by
    intro R
    induction R with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hmem hnd
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · have hrest : ∀ K : List Nat, r ∉ K →
            K.map (fun r' => if r' == r then (L.filter (fun p => p.r == r)).length + (2 - (L.filter (fun p => p.r == r)).length)
              else (L.filter (fun p => p.r == r')).length) =
            K.map (fun r' => (L.filter (fun p => p.r == r')).length) := by
          intro K hK; induction K with
          | nil => rfl
          | cons y ys ihy =>
            have hne_b : (y == r) = false := beq_eq_false_iff_ne.mpr (fun h => hK (by simp [h]))
            simp only [List.map_cons, hne_b, Bool.false_eq_true, ↓reduceIte, ihy (fun h => hK (by simp [h]))]
        rw [hrest xs hnd'.1]; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · have hne_b : (x == r) = false := beq_eq_false_iff_ne.mpr (fun h => hnd'.1 (by subst h; exact hxs))
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte, ih hxs hnd'.2]; omega
  rw [heq_sum (List.range n) (List.mem_range.mpr hr) List.nodup_range, hsum, hL.1] at hbound
  omega

theorem rowsFeasible2_of_layer_disjoint {n : Nat} {L : List Pt2} {forb : Mask128}
    (hL : IsFullLayer n L)
    (hdisj : ∀ p ∈ L, maskTest forb (p.r * n + p.c) = false) :
    rowsFeasible2 n forb = true := by
  unfold rowsFeasible2
  apply List.all_eq_true.mpr
  intro r hr
  have hr_lt : r < n := List.mem_range.mp hr
  have hrow_ge : 2 ≤ (L.filter (fun p => p.r == r)).length := rows_ge2_of_isFullLayer hL r hr_lt
  have hcols_nd : ((L.filter (fun p => p.r == r)).map Pt2.c).Nodup :=
    nodup_map_inj_on (nodup_filter _ hL.2.1) (fun p1 hp1 p2 hp2 heq => by
      have hr1 : p1.r = r := beq_iff_eq.mp (List.mem_filter.mp hp1).2
      have hr2 : p2.r = r := beq_iff_eq.mp (List.mem_filter.mp hp2).2
      cases p1; cases p2; simp_all)
  have hcols_sub : ∀ c ∈ (L.filter (fun p => p.r == r)).map Pt2.c,
      c ∈ (List.range n).filter (fun c => !maskTest forb (r * n + c)) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
    have hpL := (List.mem_filter.mp hp).1
    have hpr : p.r = r := beq_iff_eq.mp (List.mem_filter.mp hp).2
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (hL.2.2.1 p hpL).2, ?_⟩
    simp [← hpr, hdisj p hpL]
  have hfold_eq : ∀ (R : List Nat) (a : Nat),
      R.foldl (fun k c => if maskTest forb (r * n + c) then k else k + 1) a =
      a + (R.filter (fun c => !maskTest forb (r * n + c))).length := by
    intro R
    induction R with
    | nil => intro a; simp
    | cons c cs ih =>
      intro a
      simp only [List.foldl_cons, List.filter_cons]
      cases maskTest forb (r * n + c)
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih (a + 1)]
        omega
      · simp only [Bool.not_true, ↓reduceIte]; exact ih a
  have hcard_le : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro A B hnd hsub
    induction A generalizing B with
    | nil => simp
    | cons x xs ih =>
      have hx : x ∈ B := hsub x (by simp)
      have hnd' := List.nodup_cons.mp hnd
      have hrest : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd'.1 hy)).mpr (hsub y (by simp [hy]))
      have := ih (B.erase x) hnd'.2 hrest
      have hlen_er := List.length_erase_of_mem hx
      have hpos : 0 < B.length := List.length_pos_of_mem hx
      simp only [List.length_cons]; omega
  have hge := hcard_le _ _ hcols_nd hcols_sub
  rw [List.length_map] at hge
  rw [hfold_eq (List.range n) 0]
  simp only [Nat.zero_add, decide_eq_true_eq]
  omega

theorem maskDisjoint_eq_of_mem_iff {n : Nat} {L L' : List Pt2} {forb : Mask128}
    (hn : n * n ≤ 128) (hL : IsFullLayer n L) (hiff : ∀ p, p ∈ L ↔ p ∈ L')
    (hno : ∀ p ∈ L, maskTest forb (p.r * n + p.c) = false) :
    maskDisjoint (layerToMask n L') forb = true :=
  maskDisjoint_layerToMask_of_no_hit hn
    (fun p hp => hL.2.2.1 p ((hiff p).mpr hp))
    (fun p hp => hno p ((hiff p).mpr hp))

theorem find_layer_idx {n : Nat} {layers : Array (List Pt2)}
    (hComp : CompleteFullLayers n layers) {L : List Pt2} (hL : IsFullLayer n L) :
    ∃ i, i < layers.size ∧ ∀ p : Pt2, p ∈ L ↔ p ∈ layers[i]! := by
  rcases hComp L hL with ⟨L', hmem, hiff⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
  have hi' : i < layers.size := by simpa using hi
  refine ⟨i, hi', ?_⟩
  intro p
  have hget : layers[i]! = L' := by
    rw [getElem!_pos layers i hi']
    simpa [Array.getElem_toList] using heq
  rw [hget]
  exact hiff p

/-- Raw 2n-point layer lists (exact OEIS A000755 enumerations). -/
def layers8 : Array (List Pt2) :=
#[
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,0⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,2⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,2⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,2⟩],
  [⟨0,0⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,2⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,2⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,2⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,4⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,4⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,3⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,4⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,4⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,3⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,3⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,2⟩, ⟨5,6⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,4⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,6⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,0⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,7⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,7⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,7⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,0⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩]
]

def layers9 : Array (List Pt2) :=
#[
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,6⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,4⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,6⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,2⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,4⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,7⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,0⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,7⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,7⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,8⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,3⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,4⟩, ⟨7,7⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,4⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,0⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,4⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,0⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,4⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,5⟩, ⟨8,8⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,8⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,5⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,4⟩, ⟨4,3⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,4⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,4⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,0⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,8⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,1⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,4⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,0⟩, ⟨8,3⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,8⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,4⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,4⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,6⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,1⟩, ⟨8,2⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,6⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,2⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,8⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,4⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,8⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,4⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,0⟩, ⟨1,8⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,3⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,8⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,4⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,5⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,7⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,8⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,4⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,1⟩, ⟨8,2⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,4⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,4⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,6⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,2⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,4⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,3⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,6⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,3⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,4⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,4⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,4⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,6⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,3⟩, ⟨4,5⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,5⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,3⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,6⟩, ⟨0,7⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,5⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,7⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,3⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,4⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,2⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,3⟩],
  [⟨0,2⟩, ⟨0,7⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,0⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,0⟩, ⟨0,3⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,4⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,7⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,2⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,5⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,0⟩, ⟨5,3⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,0⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,7⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,0⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,3⟩, ⟨2,5⟩, ⟨3,7⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,5⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,0⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,5⟩, ⟨3,4⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,7⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,2⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,7⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,3⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,1⟩, ⟨7,3⟩, ⟨8,1⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,3⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,8⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,6⟩, ⟨0,7⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,0⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,2⟩, ⟨3,4⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,5⟩, ⟨7,7⟩, ⟨8,0⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,2⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,7⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,1⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,5⟩, ⟨0,8⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,2⟩, ⟨2,5⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,7⟩, ⟨6,0⟩, ⟨6,3⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,3⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,3⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,2⟩, ⟨5,4⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,7⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,6⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,7⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,7⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,3⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,1⟩, ⟨1,7⟩, ⟨2,6⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,5⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,3⟩, ⟨4,4⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,7⟩, ⟨4,4⟩, ⟨4,5⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,3⟩, ⟨0,4⟩, ⟨1,7⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,4⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,4⟩, ⟨4,6⟩, ⟨5,0⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,8⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,5⟩, ⟨3,7⟩, ⟨4,2⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,1⟩, ⟨6,4⟩, ⟨6,6⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,5⟩, ⟨8,8⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,0⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,1⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,3⟩, ⟨1,7⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,5⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,6⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,1⟩, ⟨1,3⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,2⟩, ⟨4,5⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,1⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,2⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,6⟩, ⟨2,2⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,4⟩, ⟨3,0⟩, ⟨3,8⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,5⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,6⟩, ⟨8,2⟩, ⟨8,3⟩],
  [⟨0,5⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,4⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,1⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,2⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,3⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,5⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,1⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,3⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,6⟩, ⟨1,3⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,6⟩, ⟨3,8⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,2⟩, ⟨6,4⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,1⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,2⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,3⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,1⟩, ⟨8,4⟩, ⟨8,5⟩],
  [⟨0,2⟩, ⟨0,3⟩, ⟨1,1⟩, ⟨1,6⟩, ⟨2,4⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,4⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,5⟩, ⟨8,8⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,4⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,6⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,5⟩, ⟨8,7⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,7⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,6⟩, ⟨4,5⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,1⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,6⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,1⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,2⟩, ⟨3,5⟩, ⟨3,6⟩, ⟨4,2⟩, ⟨4,3⟩, ⟨5,7⟩, ⟨5,8⟩, ⟨6,5⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,1⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,2⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,3⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,7⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,2⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,0⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,1⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,6⟩, ⟨8,7⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,3⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,7⟩, ⟨6,5⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,7⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,5⟩, ⟨4,6⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,7⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,1⟩, ⟨0,3⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,2⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,4⟩, ⟨8,6⟩],
  [⟨0,2⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,8⟩, ⟨2,5⟩, ⟨2,7⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,6⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,5⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,6⟩, ⟨5,1⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,3⟩, ⟨8,5⟩],
  [⟨0,1⟩, ⟨0,4⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,2⟩, ⟨4,6⟩, ⟨4,7⟩, ⟨5,5⟩, ⟨5,8⟩, ⟨6,6⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,3⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,7⟩, ⟨3,5⟩, ⟨3,8⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,2⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,5⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,2⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,2⟩, ⟨5,3⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,3⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,2⟩, ⟨1,4⟩, ⟨2,1⟩, ⟨2,8⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,0⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,1⟩, ⟨8,6⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,6⟩, ⟨1,8⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,7⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,1⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,2⟩, ⟨8,7⟩],
  [⟨0,1⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,4⟩, ⟨0,6⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,3⟩, ⟨3,5⟩, ⟨4,7⟩, ⟨4,8⟩, ⟨5,3⟩, ⟨5,5⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,2⟩, ⟨8,1⟩, ⟨8,2⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,5⟩, ⟨1,7⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,1⟩, ⟨3,3⟩, ⟨4,6⟩, ⟨4,8⟩, ⟨5,0⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,4⟩],
  [⟨0,3⟩, ⟨0,5⟩, ⟨1,4⟩, ⟨1,6⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨3,3⟩, ⟨3,7⟩, ⟨4,0⟩, ⟨4,8⟩, ⟨5,1⟩, ⟨5,6⟩, ⟨6,7⟩, ⟨6,8⟩, ⟨7,0⟩, ⟨7,4⟩, ⟨8,2⟩, ⟨8,5⟩]
]

def masks8 : Array Mask128 := layers8.map (layerToMask 8)
def masks9 : Array Mask128 := layers9.map (layerToMask 9)

def noTriple11Bool (n : Nat) (layers : Array (List Pt2)) (masks : Array Mask128) : Bool :=
  let m := layers.size
  (List.range m).all (fun i0 =>
    let l0 := layers[i0]!
    (List.range m).all (fun i2 =>
      let f := forbidMidMask n 1 1 l0 layers[i2]!
      if !rowsFeasible2 n f then true
      else (List.range m).all (fun i1 => !maskDisjoint masks[i1]! f)))

def noPat0137_n9 : Bool :=
  let n := 9
  let layers := layers9
  let masks := masks9
  let m := layers.size
  (List.range m).all (fun i0 =>
    let l0 := layers[i0]!
    (List.range m).all (fun i3 =>
      let l3 := layers[i3]!
      let f1 := forbidMidMask n 1 2 l0 l3
      if !rowsFeasible2 n f1 then true
      else
        (List.range m).all (fun i1 =>
          if !maskDisjoint masks[i1]! f1 then true
          else
            let l1 := layers[i1]!
            let f7 := maskOr (maskOr (forbidTopMask n 1 6 l0 l1) (forbidTopMask n 3 4 l0 l3))
                             (forbidTopMask n 1 2 l1 l3)
            if !rowsFeasible2 n f7 then true
            else (List.range m).all (fun i7 => !maskDisjoint masks[i7]! f7))))

def noPat01568_n9 : Bool :=
  let n := 9
  let layers := layers9
  let masks := masks9
  let m := layers.size
  (List.range m).all (fun i5 =>
    let l5 := layers[i5]!
    (List.range m).all (fun i8 =>
      let l8 := layers[i8]!
      let f6 := forbidMidMask n 1 2 l5 l8
      if !rowsFeasible2 n f6 then true
      else
        (List.range m).all (fun i6 =>
          if !maskDisjoint masks[i6]! f6 then true
          else
            let l6 := layers[i6]!
            let f0 := maskOr (forbidTopMask n 1 3 l8 l6)
                      (maskOr (forbidTopMask n 1 5 l6 l5)
                              (forbidTopMask n 3 5 l8 l5))
            if !rowsFeasible2 n f0 then true
            else
              let f1_568 := maskOr (forbidTopMask n 1 4 l6 l5)
                            (maskOr (forbidTopMask n 3 4 l8 l5)
                                    (forbidTopMask n 2 5 l8 l6))
              if !rowsFeasible2 n f1_568 then true
              else
                (List.range m).all (fun i0 =>
                  if !maskDisjoint masks[i0]! f0 then true
                  else
                    let l0 := layers[i0]!
                    let f1 := maskOr f1_568
                              (maskOr (forbidMidMask n 1 4 l0 l5)
                                      (maskOr (forbidMidMask n 1 5 l0 l6)
                                              (forbidMidMask n 1 7 l0 l8)))
                    if !rowsFeasible2 n f1 then true
                    else (List.range m).all (fun i1 => !maskDisjoint masks[i1]! f1)))))

/-- Positive control: confirms `[0, 1, 3, 4]` IS feasible on `layers9` (returns `true`). -/
def existsPat0134_n9 : Bool :=
  let n := 9
  let layers := layers9
  let masks := masks9
  let m := layers.size
  (List.range m).any (fun i0 =>
    let l0 := layers[i0]!
    (List.range m).any (fun i3 =>
      let l3 := layers[i3]!
      let f1 := forbidMidMask n 1 2 l0 l3
      if !rowsFeasible2 n f1 then false
      else
        (List.range m).any (fun i1 =>
          if !maskDisjoint masks[i1]! f1 then false
          else
            let l1 := layers[i1]!
            let f4 := maskOr (forbidTopMask n 1 3 l0 l1)
                      (maskOr (forbidTopMask n 3 1 l0 l3)
                              (forbidTopMask n 2 1 l1 l3))
            if !rowsFeasible2 n f4 then false
            else (List.range m).any (fun i4 => maskDisjoint masks[i4]! f4))))

theorem layers8_size : layers8.size = 380 := by decide
theorem layers9_size : layers9.size = 368 := by decide

theorem noTriple11_n8_ok : noTriple11Bool 8 layers8 masks8 = true := by native_decide
theorem noTriple11_n9_ok : noTriple11Bool 9 layers9 masks9 = true := by native_decide
theorem noPat0137_n9_ok : noPat0137_n9 = true := by native_decide
theorem noPat01568_n9_ok : noPat01568_n9 = true := by native_decide
theorem existsPat0134_n9_pos_control : existsPat0134_n9 = true := by native_decide

theorem masks8_get (i : Nat) (hi : i < layers8.size) :
    masks8[i]! = layerToMask 8 layers8[i]! := by
  have hi' : i < masks8.size := by simpa [masks8] using hi
  rw [getElem!_pos masks8 i hi', getElem!_pos layers8 i hi]; simp [masks8]

theorem masks9_get (i : Nat) (hi : i < layers9.size) :
    masks9[i]! = layerToMask 9 layers9[i]! := by
  have hi' : i < masks9.size := by simpa [masks9] using hi
  rw [getElem!_pos masks9 i hi', getElem!_pos layers9 i hi]; simp [masks9]

theorem pat012_forbidden_of_check {n : Nat} {layers : Array (List Pt2)} {masks : Array Mask128}
    (hn : n * n ≤ 128)
    (hComp : CompleteFullLayers n layers)
    (hmask : ∀ i, i < layers.size → masks[i]! = layerToMask n layers[i]!)
    (hchk : noTriple11Bool n layers masks = true) :
    PatternForbidden n [0, 1, 2] := by
  intro Ls hfull ⟨hlen, hcompat⟩
  have hlen3 : Ls.length = 3 := by simpa using hlen.symm
  have hL0 := hfull (Ls[0]'(by omega)) (List.getElem_mem _)
  have hL1 := hfull (Ls[1]'(by omega)) (List.getElem_mem _)
  have hL2 := hfull (Ls[2]'(by omega)) (List.getElem_mem _)
  rcases find_layer_idx hComp hL0 with ⟨i0, hi0, hiff0⟩
  rcases find_layer_idx hComp hL1 with ⟨i1, hi1, hiff1⟩
  rcases find_layer_idx hComp hL2 with ⟨i2, hi2, hiff2⟩
  have hno1 : ∀ p1 ∈ Ls[1]'(by omega),
      maskTest (forbidMidMask n 1 1 layers[i0]! layers[i2]!) (p1.r * n + p1.c) = false :=
    no_hit_mid_of_compat hn (by decide) (by decide)
      (fun p hp => hL0.2.2.1 p ((hiff0 p).mpr hp)) hL1.2.2.1
      (fun p hp => hL2.2.2.1 p ((hiff2 p).mpr hp))
      (fun p0 hp0 p1 hp1 p2 hp2 =>
        hcompat 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          p0 ((hiff0 p0).mpr hp0) p1 hp1 p2 ((hiff2 p2).mpr hp2))
  have hrf1 := rowsFeasible2_of_layer_disjoint hL1 hno1
  have hd1 : maskDisjoint masks[i1]! (forbidMidMask n 1 1 layers[i0]! layers[i2]!) = true := by
    rw [hmask i1 hi1]; exact maskDisjoint_eq_of_mem_iff hn hL1 hiff1 hno1
  have step := List.all_eq_true.mp (List.all_eq_true.mp hchk i0 (List.mem_range.mpr hi0)) i2 (List.mem_range.mpr hi2)
  simp only [hrf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at step
  have hbad := List.all_eq_true.mp step i1 (List.mem_range.mpr hi1)
  rw [hd1] at hbad; exact Bool.false_ne_true hbad

theorem pat0137_n9_forbidden (hComp : CompleteFullLayers 9 layers9) :
    PatternForbidden 9 [0, 1, 3, 7] := by
  intro Ls hfull ⟨hlen, hcompat⟩
  have hlen4 : Ls.length = 4 := by simpa using hlen.symm
  have hL0 := hfull (Ls[0]'(by omega)) (List.getElem_mem _)
  have hL1 := hfull (Ls[1]'(by omega)) (List.getElem_mem _)
  have hL2 := hfull (Ls[2]'(by omega)) (List.getElem_mem _)
  have hL3 := hfull (Ls[3]'(by omega)) (List.getElem_mem _)
  rcases find_layer_idx hComp hL0 with ⟨i0, hi0, hiff0⟩
  rcases find_layer_idx hComp hL1 with ⟨i1, hi1, hiff1⟩
  rcases find_layer_idx hComp hL2 with ⟨i3, hi3, hiff3⟩
  rcases find_layer_idx hComp hL3 with ⟨i7, hi7, hiff7⟩
  have hn : 9 * 9 ≤ 128 := by decide
  have hg0 := fun p hp => hL0.2.2.1 p ((hiff0 p).mpr hp)
  have hg1 := fun p hp => hL1.2.2.1 p ((hiff1 p).mpr hp)
  have hg3 := fun p hp => hL2.2.2.1 p ((hiff3 p).mpr hp)
  have hno1 : ∀ p1 ∈ Ls[1]'(by omega),
      maskTest (forbidMidMask 9 1 2 layers9[i0]! layers9[i3]!) (p1.r * 9 + p1.c) = false :=
    no_hit_mid_of_compat hn (by decide) (by decide) hg0 hL1.2.2.1 hg3
      (fun p0 hp0 p1 hp1 p2 hp2 =>
        hcompat 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
          p0 ((hiff0 p0).mpr hp0) p1 hp1 p2 ((hiff3 p2).mpr hp2))
  have hno7_01 := no_hit_top_of_compat hn (a := 1) (b := 6) (by decide) hL3.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 =>
      hcompat 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 ((hiff0 p0).mpr hp0) p1 ((hiff1 p1).mpr hp1) p2 hp2)
  have hno7_03 := no_hit_top_of_compat hn (a := 3) (b := 4) (by decide) hL3.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 =>
      hcompat 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 ((hiff0 p0).mpr hp0) p1 ((hiff3 p1).mpr hp1) p2 hp2)
  have hno7_13 := no_hit_top_of_compat hn (a := 1) (b := 2) (by decide) hL3.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 =>
      hcompat 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        p0 ((hiff1 p0).mpr hp0) p1 ((hiff3 p1).mpr hp1) p2 hp2)
  have hno7 : ∀ p ∈ Ls[3]'(by omega),
      maskTest (maskOr (maskOr (forbidTopMask 9 1 6 layers9[i0]! layers9[i1]!)
                               (forbidTopMask 9 3 4 layers9[i0]! layers9[i3]!))
                       (forbidTopMask 9 1 2 layers9[i1]! layers9[i3]!)) (p.r * 9 + p.c) = false := by
    intro p hp
    have hidx := idx_lt_128_of_grid hn (hL3.2.2.1 p hp)
    rw [maskTest_or_iff _ _ _ hidx, maskTest_or_iff _ _ _ hidx,
        hno7_01 p hp, hno7_03 p hp, hno7_13 p hp]; rfl
  have hrf1 := rowsFeasible2_of_layer_disjoint hL1 hno1
  have hd1 : maskDisjoint masks9[i1]! (forbidMidMask 9 1 2 layers9[i0]! layers9[i3]!) = true := by
    rw [masks9_get i1 hi1]; exact maskDisjoint_eq_of_mem_iff hn hL1 hiff1 hno1
  have hrf7 := rowsFeasible2_of_layer_disjoint hL3 hno7
  have hd7 : maskDisjoint masks9[i7]!
      (maskOr (maskOr (forbidTopMask 9 1 6 layers9[i0]! layers9[i1]!)
                      (forbidTopMask 9 3 4 layers9[i0]! layers9[i3]!))
              (forbidTopMask 9 1 2 layers9[i1]! layers9[i3]!)) = true := by
    rw [masks9_get i7 hi7]; exact maskDisjoint_eq_of_mem_iff hn hL3 hiff7 hno7
  have s0 := List.all_eq_true.mp noPat0137_n9_ok i0 (List.mem_range.mpr hi0)
  have s3 := List.all_eq_true.mp s0 i3 (List.mem_range.mpr hi3)
  simp only [hrf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s3
  have s1 := List.all_eq_true.mp s3 i1 (List.mem_range.mpr hi1)
  simp only [hd1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s1
  simp only [hrf7, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s1
  have s7 := List.all_eq_true.mp s1 i7 (List.mem_range.mpr hi7)
  rw [hd7] at s7; exact Bool.false_ne_true s7

theorem pat01568_n9_forbidden (hComp : CompleteFullLayers 9 layers9) :
    PatternForbidden 9 [0, 1, 5, 6, 8] := by
  intro Ls hfull ⟨hlen, hcompat⟩
  have hlen5 : Ls.length = 5 := by simpa using hlen.symm
  have hL0 := hfull (Ls[0]'(by omega)) (List.getElem_mem _)
  have hL1 := hfull (Ls[1]'(by omega)) (List.getElem_mem _)
  have hL2 := hfull (Ls[2]'(by omega)) (List.getElem_mem _)
  have hL3 := hfull (Ls[3]'(by omega)) (List.getElem_mem _)
  have hL4 := hfull (Ls[4]'(by omega)) (List.getElem_mem _)
  rcases find_layer_idx hComp hL0 with ⟨i0, hi0, hiff0⟩
  rcases find_layer_idx hComp hL1 with ⟨i1, hi1, hiff1⟩
  rcases find_layer_idx hComp hL2 with ⟨i5, hi5, hiff5⟩
  rcases find_layer_idx hComp hL3 with ⟨i6, hi6, hiff6⟩
  rcases find_layer_idx hComp hL4 with ⟨i8, hi8, hiff8⟩
  have hn : 9 * 9 ≤ 128 := by decide
  have hg0 := fun p hp => hL0.2.2.1 p ((hiff0 p).mpr hp)
  have hg5 := fun p hp => hL2.2.2.1 p ((hiff5 p).mpr hp)
  have hg6 := fun p hp => hL3.2.2.1 p ((hiff6 p).mpr hp)
  have hg8 := fun p hp => hL4.2.2.1 p ((hiff8 p).mpr hp)
  have hno6_58 := no_hit_mid_of_compat hn (a := 1) (b := 2) (by decide) (by decide) hg5 hL3.2.2.1 hg8
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 ((hiff5 p0).mpr hp0) p1 hp1 p2 ((hiff8 p2).mpr hp2))
  have hno0_68 := no_hit_bot_of_compat hn (a := 3) (b := 1) (by decide) hL0.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff6 p1).mpr hp1) p2 ((hiff8 p2).mpr hp2))
  have hno0_56 := no_hit_bot_of_compat hn (a := 5) (b := 1) (by decide) hL0.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff5 p1).mpr hp1) p2 ((hiff6 p2).mpr hp2))
  have hno0_58 := no_hit_bot_of_compat hn (a := 5) (b := 3) (by decide) hL0.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff5 p1).mpr hp1) p2 ((hiff8 p2).mpr hp2))
  have hno1_56 := no_hit_bot_of_compat hn (a := 4) (b := 1) (by decide) hL1.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff5 p1).mpr hp1) p2 ((hiff6 p2).mpr hp2))
  have hno1_58 := no_hit_bot_of_compat hn (a := 4) (b := 3) (by decide) hL1.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff5 p1).mpr hp1) p2 ((hiff8 p2).mpr hp2))
  have hno1_68 := no_hit_bot_of_compat hn (a := 5) (b := 2) (by decide) hL1.2.2.1
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 hp0 p1 ((hiff6 p1).mpr hp1) p2 ((hiff8 p2).mpr hp2))
  have hno1_05 := no_hit_mid_of_compat hn (a := 1) (b := 4) (by decide) (by decide) hg0 hL1.2.2.1 hg5
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 ((hiff0 p0).mpr hp0) p1 hp1 p2 ((hiff5 p2).mpr hp2))
  have hno1_06 := no_hit_mid_of_compat hn (a := 1) (b := 5) (by decide) (by decide) hg0 hL1.2.2.1 hg6
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 ((hiff0 p0).mpr hp0) p1 hp1 p2 ((hiff6 p2).mpr hp2))
  have hno1_08 := no_hit_mid_of_compat hn (a := 1) (b := 7) (by decide) (by decide) hg0 hL1.2.2.1 hg8
    (fun p0 hp0 p1 hp1 p2 hp2 => hcompat 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      p0 ((hiff0 p0).mpr hp0) p1 hp1 p2 ((hiff8 p2).mpr hp2))
  let f6 := forbidMidMask 9 1 2 layers9[i5]! layers9[i8]!
  let f0 := maskOr (forbidTopMask 9 1 3 layers9[i8]! layers9[i6]!)
            (maskOr (forbidTopMask 9 1 5 layers9[i6]! layers9[i5]!)
                    (forbidTopMask 9 3 5 layers9[i8]! layers9[i5]!))
  let f1_568 := maskOr (forbidTopMask 9 1 4 layers9[i6]! layers9[i5]!)
                (maskOr (forbidTopMask 9 3 4 layers9[i8]! layers9[i5]!)
                        (forbidTopMask 9 2 5 layers9[i8]! layers9[i6]!))
  let f1 := maskOr f1_568
            (maskOr (forbidMidMask 9 1 4 layers9[i0]! layers9[i5]!)
                    (maskOr (forbidMidMask 9 1 5 layers9[i0]! layers9[i6]!)
                            (forbidMidMask 9 1 7 layers9[i0]! layers9[i8]!)))
  have hno0 : ∀ p ∈ Ls[0]'(by omega), maskTest f0 (p.r * 9 + p.c) = false := by
    intro p hp
    have hidx := idx_lt_128_of_grid hn (hL0.2.2.1 p hp)
    change maskTest (maskOr _ (maskOr _ _)) _ = false
    rw [maskTest_or_iff _ _ _ hidx, maskTest_or_iff _ _ _ hidx,
        hno0_68 p hp, hno0_56 p hp, hno0_58 p hp]; rfl
  have hno1_568 : ∀ p ∈ Ls[1]'(by omega), maskTest f1_568 (p.r * 9 + p.c) = false := by
    intro p hp
    have hidx := idx_lt_128_of_grid hn (hL1.2.2.1 p hp)
    change maskTest (maskOr _ (maskOr _ _)) _ = false
    rw [maskTest_or_iff _ _ _ hidx, maskTest_or_iff _ _ _ hidx,
        hno1_56 p hp, hno1_58 p hp, hno1_68 p hp]; rfl
  have hno1 : ∀ p ∈ Ls[1]'(by omega), maskTest f1 (p.r * 9 + p.c) = false := by
    intro p hp
    have hidx := idx_lt_128_of_grid hn (hL1.2.2.1 p hp)
    change maskTest (maskOr f1_568 (maskOr _ (maskOr _ _))) _ = false
    rw [maskTest_or_iff _ _ _ hidx, hno1_568 p hp, maskTest_or_iff _ _ _ hidx,
        maskTest_or_iff _ _ _ hidx, hno1_05 p hp, hno1_06 p hp, hno1_08 p hp]; rfl
  have hrf6 := rowsFeasible2_of_layer_disjoint hL3 hno6_58
  have hrf0 := rowsFeasible2_of_layer_disjoint hL0 hno0
  have hrf1_568 := rowsFeasible2_of_layer_disjoint hL1 hno1_568
  have hrf1 := rowsFeasible2_of_layer_disjoint hL1 hno1
  have hd6 : maskDisjoint masks9[i6]! f6 = true := by
    rw [masks9_get i6 hi6]; exact maskDisjoint_eq_of_mem_iff hn hL3 hiff6 hno6_58
  have hd0 : maskDisjoint masks9[i0]! f0 = true := by
    rw [masks9_get i0 hi0]; exact maskDisjoint_eq_of_mem_iff hn hL0 hiff0 hno0
  have hd1 : maskDisjoint masks9[i1]! f1 = true := by
    rw [masks9_get i1 hi1]; exact maskDisjoint_eq_of_mem_iff hn hL1 hiff1 hno1
  dsimp only [f6, f0, f1_568, f1] at hrf6 hrf0 hrf1_568 hrf1 hd6 hd0 hd1
  have s5 := List.all_eq_true.mp noPat01568_n9_ok i5 (List.mem_range.mpr hi5)
  have s8 := List.all_eq_true.mp s5 i8 (List.mem_range.mpr hi8)
  simp only [hrf6, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s8
  have s6 := List.all_eq_true.mp s8 i6 (List.mem_range.mpr hi6)
  simp only [hd6, hrf0, hrf1_568, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s6
  have s0 := List.all_eq_true.mp s6 i0 (List.mem_range.mpr hi0)
  simp only [hd0, hrf1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at s0
  have s1 := List.all_eq_true.mp s0 i1 (List.mem_range.mpr hi1)
  rw [hd1] at s1; exact Bool.false_ne_true s1

/-- End-to-end Lean 4 upper bound for `n = 8`: assuming completeness of `layers8`
(certified externally by Kissat 4.0.5 UNSAT), every 3D no-three-in-line set in `{0..7}^3`
has at most `124` points. -/
theorem a8_le_124_from_L8 (hComp : CompleteFullLayers 8 layers8)
    {S : List Pt3} (hS : NoThreeInLine 8 S) : S.length ≤ 124 := by
  apply ub_n8 _ hS
  intro pat hpat
  simp only [pats8, List.mem_singleton] at hpat
  subst hpat
  exact pat012_forbidden_of_check (by decide) hComp masks8_get noTriple11_n8_ok

/-- End-to-end Lean 4 upper bound for `n = 9`: assuming completeness of `layers9`
(certified externally by Kissat 4.0.5 UNSAT), every 3D no-three-in-line set in `{0..8}^3`
has at most `157` points (strictly improving Usta's Dec 2026 bound of `158`). -/
theorem a9_le_157_from_L9 (hComp : CompleteFullLayers 9 layers9)
    {S : List Pt3} (hS : NoThreeInLine 9 S) : S.length ≤ 157 := by
  apply ub_n9 _ hS
  intro pat hpat
  simp only [pats9, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl
  · exact pat012_forbidden_of_check (by decide) hComp masks9_get noTriple11_n9_ok
  · exact pat0137_n9_forbidden hComp
  · exact pat01568_n9_forbidden hComp

end A399138
