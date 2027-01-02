-- Pure-kernel subset-covering upper-bound theorems for OEIS A399138 (n = 8..13).
-- ZERO `native_decide`, ZERO `sorry`, pure standard Lean 4 axioms only.

import A399138.Defs

set_option maxRecDepth 8192

namespace A399138

structure PatWit where
  patIdx : Nat
  c : Nat
  t : Nat
  rev : Bool
  deriving Repr, DecidableEq

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

theorem le_listMax_of_mem {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMax xs
  | [], h => by cases h
  | y :: ys, h => by
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax_of_mem h') (Nat.le_max_right _ _)

def checkWit (pats : List (List Nat)) (H : List Nat) (w : PatWit) : Bool :=
  if w.c > 0 then
    match pats[w.patIdx]? with
    | none => false
    | some pat =>
      let span := listMax pat
      pat.all (fun p =>
        let z := if w.rev then w.t + w.c * (span - p) else w.t + w.c * p
        H.contains z)
  else
    false

def sublistsLen {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (sublistsLen k xs).map (x :: ·) ++ sublistsLen (k + 1) xs

theorem mem_sublistsLen_of_sublist {α : Type} :
    ∀ {k : Nat} {s l : List α}, s.Sublist l → s.length = k → s ∈ sublistsLen k l
  | 0, s, _, _, hlen => by
    cases s
    · simp [sublistsLen]
    · simp at hlen
  | _ + 1, _, [], hsub, hlen => by
    cases hsub; simp at hlen
  | k + 1, s, x :: xs, hsub, hlen => by
    simp only [sublistsLen, List.mem_append, List.mem_map]
    cases hsub with
    | cons _ hrest =>
      exact Or.inr (mem_sublistsLen_of_sublist hrest hlen)
    | cons_cons _ hrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact Or.inl ⟨_, mem_sublistsLen_of_sublist hrest hlen, rfl⟩

def allWitsValid (n : Nat) (pats : List (List Nat)) : List (List Nat) → List PatWit → Bool
  | [], [] => true
  | s :: ss, w :: ws => checkWit pats s w && allWitsValid n pats ss ws
  | _, _ => false

theorem exists_wit_of_allWitsValid {n : Nat} {pats : List (List Nat)} :
    ∀ {ss : List (List Nat)} {ws : List PatWit},
      allWitsValid n pats ss ws = true →
      ∀ s ∈ ss, ∃ w, checkWit pats s w = true
  | [], _, _, _, h => by cases h
  | _ :: _, [], hok, _, _ => by simp [allWitsValid] at hok
  | s₀ :: ss, w₀ :: ws, hok, s, hs => by
    simp only [allWitsValid, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨w₀, hok.1⟩
    · exact exists_wit_of_allWitsValid hok.2 s hs'

theorem not_full_of_checkWit {n : Nat} {S : List Pt3} {pats : List (List Nat)}
    {H : List Nat} {w : PatWit}
    (hS : NoThreeInLine n S)
    (hforb : AllPatternsForbidden n pats)
    (hsub : ∀ z ∈ H, z ∈ fullHeights n S)
    (hok : checkWit pats H w = true) : False := by
  unfold checkWit at hok
  by_cases hc : w.c > 0
  · simp only [hc, ↓reduceIte] at hok
    cases hp : pats[w.patIdx]? with
    | none => simp [hp] at hok
    | some pat =>
      simp only [hp] at hok
      have hpat_mem : pat ∈ pats := by
        rcases List.getElem?_eq_some_iff.mp hp with ⟨hidx, rfl⟩
        exact List.getElem_mem hidx
      have hall := List.all_eq_true.mp hok
      apply not_all_full_of_affine_forbidden hS hforb hpat_mem w.t w.c hc w.rev (listMax pat)
        (fun p hp => le_listMax_of_mem hp)
      intro p hp
      have hmemH : (if w.rev then w.t + w.c * (listMax pat - p) else w.t + w.c * p) ∈ H :=
        List.contains_iff_mem.mp (hall p hp)
      exact hsub _ hmemH
  · simp only [hc, ↓reduceIte] at hok
    exact Bool.false_ne_true hok

theorem fullHeights_le_of_cover {n F : Nat} {pats : List (List Nat)} {wits : List PatWit}
    (hcov : allWitsValid n pats (sublistsLen (F + 1) (List.range n)) wits = true)
    (hforb : AllPatternsForbidden n pats)
    {S : List Pt3} (hS : NoThreeInLine n S) :
    (fullHeights n S).length ≤ F := by
  by_cases hle : (fullHeights n S).length ≤ F
  · exact hle
  · exfalso
    have hge : F + 1 ≤ (fullHeights n S).length := by omega
    have hsub_full : (fullHeights n S).Sublist (List.range n) := List.filter_sublist
    have hlen_take : ((fullHeights n S).take (F + 1)).length = F + 1 := by
      rw [List.length_take]; omega
    have hsub_take : ((fullHeights n S).take (F + 1)).Sublist (List.range n) :=
      List.Sublist.trans (List.take_sublist _ _) hsub_full
    have hmem := mem_sublistsLen_of_sublist hsub_take hlen_take
    rcases exists_wit_of_allWitsValid hcov _ hmem with ⟨w, hw⟩
    exact not_full_of_checkWit hS hforb
      (fun z hz => List.mem_of_mem_take hz) hw

theorem upper_bound_of_subset_cover {n F : Nat} {pats : List (List Nat)} {wits : List PatWit}
    (hcov : allWitsValid n pats (sublistsLen (F + 1) (List.range n)) wits = true)
    (hforb : AllPatternsForbidden n pats)
    {S : List Pt3} (hS : NoThreeInLine n S) :
    S.length ≤ 2 * n * n - (n - F) :=
  lemma1_upper_bound hS (fullHeights_le_of_cover hcov hforb hS)

def pats8 : List (List Nat) := [[0, 1, 2]]

def wits8 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,3,false⟩, ⟨0,3,0,false⟩, ⟨0,3,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,3,0,false⟩,
  ⟨0,1,4,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨0,1,5,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,3,0,false⟩,
  ⟨0,2,3,false⟩, ⟨0,3,0,false⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,1,5,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,3,0,false⟩, ⟨0,1,5,false⟩, ⟨0,1,4,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,4,false⟩, ⟨0,3,1,false⟩, ⟨0,2,2,false⟩, ⟨0,1,5,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,3,1,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,4,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,5,false⟩, ⟨0,1,4,false⟩, ⟨0,1,3,false⟩
]

theorem cover8_ok : allWitsValid 8 pats8 (sublistsLen 5 (List.range 8)) wits8 = true := by
  decide

/-- Certified upper bound `a(8) ≤ 124` conditional only on forbidden patterns `pats8`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n8 (hforb : AllPatternsForbidden 8 pats8)
    {S : List Pt3} (hS : NoThreeInLine 8 S) : S.length ≤ 124 := by
  have h := upper_bound_of_subset_cover (n := 8) (F := 4) (pats := pats8) (wits := wits8)
    cover8_ok hforb hS
  omega


def pats9 : List (List Nat) := [[0, 1, 2], [0, 1, 3, 7], [0, 1, 5, 6, 8]]

def wits9 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,3,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,1,false⟩, ⟨0,4,0,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨1,1,0,false⟩, ⟨0,1,4,false⟩, ⟨0,3,1,false⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨0,2,4,false⟩, ⟨0,3,1,false⟩, ⟨0,1,5,false⟩,
  ⟨2,1,0,false⟩, ⟨1,1,1,true⟩, ⟨0,1,6,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,3,0,false⟩,
  ⟨0,2,3,false⟩, ⟨0,3,2,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,1,0,true⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,1,5,false⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨0,1,6,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,3,0,false⟩, ⟨0,2,4,false⟩, ⟨0,4,0,false⟩, ⟨0,1,5,false⟩, ⟨0,3,0,false⟩, ⟨0,2,3,false⟩,
  ⟨0,1,6,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,4,0,false⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,4,false⟩, ⟨0,3,1,false⟩, ⟨0,3,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,3,1,false⟩, ⟨0,1,5,false⟩, ⟨0,3,2,false⟩,
  ⟨0,3,2,false⟩, ⟨0,1,6,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,3,1,false⟩, ⟨0,2,4,false⟩, ⟨0,3,1,false⟩,
  ⟨0,1,5,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,1,6,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,3,1,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,5,false⟩,
  ⟨0,3,2,false⟩, ⟨0,2,3,false⟩, ⟨0,1,6,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,3,2,false⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩, ⟨0,1,4,false⟩
]

theorem cover9_ok : allWitsValid 9 pats9 (sublistsLen 5 (List.range 9)) wits9 = true := by
  decide

/-- Certified upper bound `a(9) ≤ 157` conditional only on forbidden patterns `pats9`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n9 (hforb : AllPatternsForbidden 9 pats9)
    {S : List Pt3} (hS : NoThreeInLine 9 S) : S.length ≤ 157 := by
  have h := upper_bound_of_subset_cover (n := 9) (F := 4) (pats := pats9) (wits := wits9)
    cover9_ok hforb hS
  omega


def pats10 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 5], [0, 1, 2, 6], [0, 1, 3, 6], [0, 1, 2, 7, 8, 9], [0, 1, 3, 4, 7, 8], [0, 1, 3, 4, 7, 9], [0, 1, 3, 4, 8, 9], [0, 1, 4, 5, 8, 9]]

def wits10 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,2,0,false⟩,
  ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨1,2,1,true⟩, ⟨2,1,0,false⟩, ⟨4,1,0,false⟩,
  ⟨4,1,0,false⟩, ⟨4,1,0,false⟩, ⟨6,1,0,false⟩, ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨5,1,0,false⟩,
  ⟨1,2,0,true⟩, ⟨0,3,0,false⟩, ⟨7,1,0,false⟩, ⟨8,1,0,false⟩, ⟨9,1,0,false⟩, ⟨0,2,1,false⟩, ⟨3,1,0,false⟩, ⟨0,3,0,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,1,3,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨4,1,3,true⟩, ⟨0,1,4,false⟩,
  ⟨1,1,4,false⟩, ⟨2,1,1,true⟩, ⟨7,1,0,true⟩, ⟨1,2,1,true⟩, ⟨10,1,0,false⟩, ⟨1,1,4,true⟩, ⟨5,1,1,true⟩, ⟨1,2,0,true⟩,
  ⟨2,1,4,true⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨9,1,0,true⟩, ⟨1,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩,
  ⟨1,1,3,true⟩, ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨3,1,2,false⟩, ⟨0,2,3,false⟩, ⟨5,1,2,false⟩, ⟨2,1,3,true⟩, ⟨0,3,0,false⟩,
  ⟨0,3,0,false⟩, ⟨4,1,3,true⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,2,0,false⟩, ⟨3,1,0,true⟩, ⟨1,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,2,0,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨8,1,0,true⟩, ⟨1,1,5,true⟩,
  ⟨0,1,6,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨2,1,0,true⟩, ⟨1,1,4,true⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,1,4,true⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨0,3,0,false⟩, ⟨0,2,3,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨1,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩,
  ⟨2,1,1,false⟩, ⟨4,1,1,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,true⟩, ⟨5,1,1,false⟩, ⟨1,2,1,true⟩, ⟨7,1,1,false⟩,
  ⟨0,2,2,false⟩, ⟨3,1,1,false⟩, ⟨0,2,2,false⟩, ⟨2,1,4,true⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨7,1,1,true⟩, ⟨1,1,5,true⟩,
  ⟨0,1,6,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,4,true⟩,
  ⟨5,1,1,true⟩, ⟨3,1,3,false⟩, ⟨2,1,4,true⟩, ⟨0,1,5,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨1,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨0,2,2,false⟩, ⟨2,1,2,false⟩,
  ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨5,1,2,false⟩, ⟨0,2,3,false⟩, ⟨0,1,6,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩,
  ⟨1,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,2,3,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,4,false⟩
]

theorem cover10_ok : allWitsValid 10 pats10 (sublistsLen 6 (List.range 10)) wits10 = true := by
  decide

/-- Certified upper bound `a(10) ≤ 195` conditional only on forbidden patterns `pats10`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n10 (hforb : AllPatternsForbidden 10 pats10)
    {S : List Pt3} (hS : NoThreeInLine 10 S) : S.length ≤ 195 := by
  have h := upper_bound_of_subset_cover (n := 10) (F := 5) (pats := pats10) (wits := wits10)
    cover10_ok hforb hS
  omega


def pats11 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 5], [0, 1, 3, 6], [0, 2, 3, 6], [0, 1, 4, 5, 8, 9], [0, 1, 4, 5, 9, 10], [0, 1, 4, 6, 9, 10], [0, 2, 3, 7, 8, 10], [0, 1, 2, 7, 8], [0, 1, 2, 7, 9], [0, 1, 2, 8, 9], [0, 1, 3, 4, 9], [0, 1, 3, 7, 8], [0, 1, 3, 7, 9]]

def wits11 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩,
  ⟨2,1,0,false⟩, ⟨1,2,1,true⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨10,1,0,false⟩, ⟨11,1,0,false⟩,
  ⟨3,2,0,false⟩, ⟨12,1,0,false⟩, ⟨1,2,2,true⟩, ⟨3,2,0,false⟩, ⟨10,1,0,false⟩, ⟨10,1,0,false⟩, ⟨11,1,0,false⟩, ⟨12,1,0,false⟩,
  ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨4,1,0,false⟩, ⟨1,2,0,true⟩, ⟨0,3,0,false⟩,
  ⟨4,1,0,false⟩, ⟨5,1,1,false⟩, ⟨5,1,1,false⟩, ⟨0,3,1,false⟩, ⟨13,1,0,false⟩, ⟨3,2,0,true⟩, ⟨13,1,0,false⟩, ⟨0,2,1,false⟩,
  ⟨3,1,0,false⟩, ⟨0,3,0,false⟩, ⟨3,1,0,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨3,1,0,false⟩,
  ⟨1,2,1,false⟩, ⟨2,1,3,true⟩, ⟨0,3,0,false⟩, ⟨4,1,0,false⟩, ⟨0,3,0,false⟩, ⟨2,2,0,true⟩, ⟨0,3,0,false⟩, ⟨12,1,0,true⟩,
  ⟨14,1,0,false⟩, ⟨15,1,0,false⟩, ⟨11,1,1,true⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨5,1,1,true⟩,
  ⟨1,2,1,true⟩, ⟨0,3,1,false⟩, ⟨6,1,0,false⟩, ⟨3,2,0,true⟩, ⟨7,1,0,false⟩, ⟨1,1,4,true⟩, ⟨4,1,1,true⟩, ⟨0,3,1,false⟩,
  ⟨1,2,0,true⟩, ⟨0,2,4,false⟩, ⟨8,1,0,false⟩, ⟨2,1,4,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨3,2,0,true⟩, ⟨0,1,5,false⟩,
  ⟨1,1,5,false⟩, ⟨2,1,5,false⟩, ⟨13,1,0,true⟩, ⟨2,2,0,true⟩, ⟨7,1,0,true⟩, ⟨1,1,5,true⟩, ⟨14,1,0,true⟩, ⟨1,2,1,true⟩,
  ⟨2,1,5,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨13,1,1,true⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,true⟩,
  ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,3,true⟩, ⟨4,1,0,true⟩, ⟨0,3,0,false⟩,
  ⟨3,2,0,false⟩, ⟨3,1,2,false⟩, ⟨0,2,3,false⟩, ⟨3,1,2,false⟩, ⟨4,1,2,false⟩, ⟨4,1,2,false⟩, ⟨14,1,2,false⟩, ⟨2,1,3,true⟩,
  ⟨0,3,0,false⟩, ⟨3,2,0,false⟩, ⟨0,3,0,false⟩, ⟨1,2,2,true⟩, ⟨0,3,0,false⟩, ⟨11,1,0,true⟩, ⟨9,1,0,false⟩, ⟨14,1,2,true⟩,
  ⟨10,1,2,true⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,2,0,false⟩, ⟨3,1,0,true⟩, ⟨2,2,0,false⟩,
  ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨2,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨2,2,0,false⟩, ⟨1,2,0,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨2,1,2,true⟩,
  ⟨5,1,2,true⟩, ⟨1,2,2,true⟩, ⟨3,2,0,false⟩, ⟨1,1,5,true⟩, ⟨4,1,2,true⟩, ⟨3,1,5,true⟩, ⟨2,1,5,true⟩, ⟨0,1,6,false⟩,
  ⟨1,1,6,false⟩, ⟨3,2,0,false⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨1,1,4,true⟩, ⟨0,3,0,false⟩,
  ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨0,2,4,false⟩, ⟨0,3,0,false⟩, ⟨2,1,4,true⟩, ⟨3,2,0,true⟩, ⟨4,1,4,true⟩, ⟨3,2,0,true⟩,
  ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩, ⟨0,3,0,false⟩, ⟨2,2,0,true⟩, ⟨0,3,0,false⟩, ⟨0,2,3,false⟩, ⟨3,1,3,true⟩,
  ⟨0,2,3,false⟩, ⟨2,1,5,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,1,7,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨2,1,4,false⟩, ⟨1,1,5,true⟩, ⟨3,2,0,true⟩, ⟨3,1,4,false⟩,
  ⟨2,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨4,1,4,true⟩, ⟨0,2,4,false⟩, ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨1,1,5,false⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,6,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩,
  ⟨2,1,1,false⟩, ⟨1,2,2,true⟩, ⟨2,1,1,false⟩, ⟨10,1,1,false⟩, ⟨11,1,1,false⟩, ⟨12,1,1,false⟩, ⟨10,1,1,false⟩, ⟨0,1,4,false⟩,
  ⟨0,2,2,false⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨4,1,1,false⟩, ⟨1,2,1,true⟩, ⟨0,3,1,false⟩, ⟨5,1,2,false⟩, ⟨5,1,2,false⟩,
  ⟨13,1,1,false⟩, ⟨0,2,2,false⟩, ⟨3,1,1,false⟩, ⟨0,3,1,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,2,2,false⟩, ⟨2,1,4,true⟩,
  ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨12,1,1,true⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨2,1,2,true⟩, ⟨5,1,2,true⟩, ⟨1,2,2,true⟩,
  ⟨6,1,1,false⟩, ⟨1,1,5,true⟩, ⟨4,1,2,true⟩, ⟨1,2,1,true⟩, ⟨2,1,5,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨13,1,1,true⟩,
  ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,4,true⟩, ⟨4,1,1,true⟩, ⟨0,3,1,false⟩, ⟨3,1,3,false⟩,
  ⟨0,2,4,false⟩, ⟨4,1,3,false⟩, ⟨2,1,4,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨11,1,1,true⟩, ⟨0,1,5,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨3,1,1,true⟩, ⟨1,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩,
  ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨5,1,3,true⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨2,1,1,true⟩, ⟨1,1,5,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨2,1,5,true⟩, ⟨0,1,6,false⟩,
  ⟨0,2,4,false⟩, ⟨0,3,1,false⟩, ⟨0,2,4,false⟩, ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨1,1,6,true⟩,
  ⟨0,1,7,false⟩, ⟨0,1,6,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨2,1,2,false⟩, ⟨2,1,2,false⟩, ⟨2,1,2,false⟩, ⟨10,1,2,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩,
  ⟨1,1,3,true⟩, ⟨4,1,2,false⟩, ⟨1,2,2,true⟩, ⟨5,1,3,false⟩, ⟨0,2,3,false⟩, ⟨3,1,2,false⟩, ⟨0,2,3,false⟩, ⟨2,1,5,true⟩,
  ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨5,1,3,true⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,true⟩, ⟨1,1,5,true⟩, ⟨4,1,2,true⟩, ⟨3,1,4,false⟩, ⟨2,1,5,true⟩, ⟨0,1,6,false⟩,
  ⟨0,2,2,false⟩, ⟨1,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨1,1,6,true⟩,
  ⟨0,1,7,false⟩, ⟨0,1,6,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨2,1,3,false⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨4,1,3,false⟩, ⟨0,2,4,false⟩,
  ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨1,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,1,6,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,4,false⟩, ⟨0,1,7,false⟩, ⟨0,1,6,false⟩, ⟨0,1,5,false⟩
]

theorem cover11_ok : allWitsValid 11 pats11 (sublistsLen 6 (List.range 11)) wits11 = true := by
  decide

/-- Certified upper bound `a(11) ≤ 236` conditional only on forbidden patterns `pats11`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n11 (hforb : AllPatternsForbidden 11 pats11)
    {S : List Pt3} (hS : NoThreeInLine 11 S) : S.length ≤ 236 := by
  have h := upper_bound_of_subset_cover (n := 11) (F := 5) (pats := pats11) (wits := wits11)
    cover11_ok hforb hS
  omega


def pats12 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 5], [0, 1, 2, 6], [0, 1, 3, 6], [0, 1, 4, 7], [0, 1, 2, 8, 9, 10], [0, 1, 2, 8, 9, 11], [0, 1, 2, 8, 10, 11], [0, 1, 2, 9, 10, 11], [0, 1, 3, 4, 8, 9], [0, 1, 3, 4, 8, 11], [0, 1, 3, 4, 9, 10], [0, 1, 3, 4, 9, 11], [0, 1, 3, 4, 10, 11], [0, 1, 3, 7, 8, 10], [0, 1, 3, 7, 9, 10], [0, 1, 3, 8, 9, 11], [0, 1, 3, 8, 10, 11], [0, 1, 4, 5, 8, 9], [0, 1, 4, 5, 9, 10], [0, 1, 4, 5, 10, 11], [0, 1, 4, 6, 9, 10], [0, 1, 4, 6, 9, 11], [0, 1, 4, 6, 10, 11], [0, 1, 4, 8, 9, 11], [0, 1, 5, 6, 10, 11], [0, 1, 5, 7, 8, 10], [0, 2, 3, 6], [0, 1, 6, 8, 9, 11], [0, 2, 3, 5, 9, 11], [0, 2, 3, 7, 8, 10], [0, 2, 3, 7, 8, 11], [0, 2, 3, 8, 9, 11], [0, 2, 4, 7, 9, 11], [0, 2, 5, 6, 9, 11], [0, 3, 4, 7, 8, 11], [0, 1, 2, 5, 7], [0, 1, 2, 5, 10], [0, 1, 2, 7, 8], [0, 1, 2, 7, 9], [0, 1, 2, 7, 10]]

def wits12 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨3,1,0,false⟩, ⟨3,1,0,false⟩, ⟨3,1,0,false⟩, ⟨2,2,0,false⟩, ⟨3,1,0,false⟩, ⟨4,1,2,true⟩, ⟨1,2,1,true⟩,
  ⟨37,1,0,false⟩, ⟨37,1,0,false⟩, ⟨5,1,1,false⟩, ⟨5,1,1,false⟩, ⟨0,3,2,false⟩, ⟨38,1,0,false⟩, ⟨2,2,1,true⟩, ⟨38,1,0,false⟩,
  ⟨3,1,0,false⟩, ⟨3,1,0,false⟩, ⟨2,2,0,false⟩, ⟨3,1,0,false⟩, ⟨3,1,0,false⟩, ⟨1,2,2,true⟩, ⟨3,1,0,false⟩, ⟨2,2,0,false⟩,
  ⟨3,1,0,false⟩, ⟨2,2,0,false⟩, ⟨39,1,0,false⟩, ⟨39,1,0,false⟩, ⟨39,1,0,false⟩, ⟨40,1,0,false⟩, ⟨40,1,0,false⟩, ⟨41,1,0,false⟩,
  ⟨6,1,0,false⟩, ⟨7,1,0,false⟩, ⟨8,1,0,false⟩, ⟨9,1,0,false⟩, ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩,
  ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨4,1,0,false⟩, ⟨1,2,0,true⟩, ⟨0,3,0,false⟩, ⟨4,1,0,false⟩, ⟨4,1,0,false⟩, ⟨5,1,0,false⟩,
  ⟨5,1,0,false⟩, ⟨0,3,1,false⟩, ⟨2,2,1,false⟩, ⟨10,1,0,false⟩, ⟨2,2,0,true⟩, ⟨11,1,0,false⟩, ⟨12,1,0,false⟩, ⟨13,1,0,false⟩,
  ⟨14,1,0,false⟩, ⟨0,2,1,false⟩, ⟨2,1,0,false⟩, ⟨0,3,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,1,0,false⟩,
  ⟨4,1,0,false⟩, ⟨0,3,0,false⟩, ⟨4,1,0,false⟩, ⟨2,2,1,false⟩, ⟨0,3,0,false⟩, ⟨4,1,0,false⟩, ⟨4,1,0,false⟩, ⟨0,3,0,false⟩,
  ⟨0,3,0,false⟩, ⟨4,1,0,false⟩, ⟨3,1,3,true⟩, ⟨15,1,0,false⟩, ⟨2,2,1,false⟩, ⟨16,1,0,false⟩, ⟨1,2,3,true⟩, ⟨2,2,1,false⟩,
  ⟨40,1,1,true⟩, ⟨17,1,0,false⟩, ⟨18,1,0,false⟩, ⟨8,1,0,true⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨3,1,0,true⟩, ⟨3,1,0,true⟩,
  ⟨3,1,0,true⟩, ⟨5,1,0,false⟩, ⟨1,2,1,true⟩, ⟨0,3,1,false⟩, ⟨5,1,0,false⟩, ⟨19,1,0,false⟩, ⟨2,2,0,true⟩, ⟨5,1,4,false⟩,
  ⟨20,1,0,false⟩, ⟨2,2,1,true⟩, ⟨21,1,0,false⟩, ⟨1,1,4,true⟩, ⟨4,1,1,true⟩, ⟨0,3,1,false⟩, ⟨4,1,1,true⟩, ⟨1,2,0,true⟩,
  ⟨0,2,4,false⟩, ⟨1,2,0,true⟩, ⟨22,1,0,false⟩, ⟨23,1,0,false⟩, ⟨24,1,0,false⟩, ⟨5,1,0,false⟩, ⟨0,3,1,false⟩, ⟨5,1,0,false⟩,
  ⟨0,3,1,false⟩, ⟨5,1,0,false⟩, ⟨0,3,1,false⟩, ⟨2,2,0,true⟩, ⟨25,1,0,false⟩, ⟨2,2,0,true⟩, ⟨41,1,1,true⟩, ⟨0,1,5,false⟩,
  ⟨1,1,5,false⟩, ⟨3,1,1,true⟩, ⟨3,1,1,true⟩, ⟨10,1,0,true⟩, ⟨2,1,5,false⟩, ⟨4,1,5,false⟩, ⟨20,1,0,true⟩, ⟨2,2,1,true⟩,
  ⟨26,1,0,false⟩, ⟨1,1,5,true⟩, ⟨27,1,0,false⟩, ⟨28,1,5,false⟩, ⟨1,2,1,true⟩, ⟨0,2,5,false⟩, ⟨24,1,0,true⟩, ⟨38,1,0,true⟩,
  ⟨2,2,1,true⟩, ⟨4,1,5,true⟩, ⟨2,2,1,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨39,1,0,true⟩, ⟨12,1,0,true⟩, ⟨2,1,6,false⟩,
  ⟨21,1,0,true⟩, ⟨1,1,6,true⟩, ⟨29,1,0,false⟩, ⟨2,1,6,true⟩, ⟨38,1,1,true⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨14,1,0,true⟩,
  ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩,
  ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,3,true⟩,
  ⟨4,1,0,true⟩, ⟨0,3,0,false⟩, ⟨2,2,0,false⟩, ⟨4,1,0,true⟩, ⟨2,1,2,false⟩, ⟨0,2,3,false⟩, ⟨2,1,2,false⟩, ⟨1,2,3,false⟩,
  ⟨4,1,2,false⟩, ⟨4,1,2,false⟩, ⟨0,3,2,false⟩, ⟨27,1,0,true⟩, ⟨30,1,0,false⟩, ⟨29,1,0,true⟩, ⟨3,1,2,true⟩, ⟨0,3,0,false⟩,
  ⟨2,2,0,false⟩, ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨1,2,2,true⟩, ⟨28,1,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,2,0,false⟩,
  ⟨3,1,3,true⟩, ⟨31,1,0,false⟩, ⟨32,1,0,false⟩, ⟨15,1,0,true⟩, ⟨1,2,3,true⟩, ⟨25,1,0,true⟩, ⟨39,1,2,true⟩, ⟨33,1,0,false⟩,
  ⟨17,1,0,true⟩, ⟨7,1,0,true⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,2,0,false⟩,
  ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨0,3,2,false⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩,
  ⟨2,1,0,true⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨4,1,4,true⟩, ⟨34,1,0,false⟩,
  ⟨5,1,4,true⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨1,2,0,false⟩, ⟨40,1,2,true⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨2,2,0,false⟩,
  ⟨3,1,5,false⟩, ⟨5,1,2,true⟩, ⟨1,2,2,true⟩, ⟨0,3,2,false⟩, ⟨2,2,0,false⟩, ⟨35,1,0,false⟩, ⟨2,2,0,false⟩, ⟨1,1,5,true⟩,
  ⟨4,1,2,true⟩, ⟨0,3,2,false⟩, ⟨2,1,5,true⟩, ⟨0,2,5,false⟩, ⟨23,1,0,true⟩, ⟨5,1,2,true⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩,
  ⟨3,1,5,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨3,1,2,true⟩, ⟨2,2,0,false⟩, ⟨2,1,6,false⟩, ⟨2,2,0,false⟩, ⟨1,1,6,true⟩,
  ⟨30,1,0,true⟩, ⟨1,2,2,true⟩, ⟨2,2,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨13,1,0,true⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩,
  ⟨1,1,3,false⟩, ⟨3,1,3,false⟩, ⟨2,2,0,true⟩, ⟨5,1,4,false⟩, ⟨3,1,3,false⟩, ⟨3,1,3,false⟩, ⟨39,1,3,false⟩, ⟨1,1,4,true⟩,
  ⟨0,3,0,false⟩, ⟨5,1,0,true⟩, ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨0,2,4,false⟩, ⟨1,2,0,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨28,1,0,true⟩, ⟨3,1,3,true⟩, ⟨2,2,0,true⟩, ⟨36,1,0,false⟩, ⟨4,1,4,true⟩, ⟨1,2,3,true⟩, ⟨5,1,3,false⟩, ⟨2,2,0,true⟩,
  ⟨32,1,0,true⟩, ⟨2,2,0,true⟩, ⟨39,1,3,true⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩, ⟨1,1,3,true⟩, ⟨0,3,0,false⟩,
  ⟨2,1,5,false⟩, ⟨4,1,0,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨4,1,0,true⟩, ⟨0,2,3,false⟩, ⟨2,1,3,true⟩, ⟨1,2,3,false⟩,
  ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩, ⟨37,1,3,true⟩, ⟨28,1,5,true⟩, ⟨4,1,5,true⟩, ⟨3,1,5,true⟩, ⟨0,1,6,false⟩,
  ⟨1,1,6,false⟩, ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨5,1,0,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,1,6,true⟩,
  ⟨0,3,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨11,1,0,true⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩, ⟨3,1,0,true⟩, ⟨3,1,0,true⟩, ⟨3,1,0,true⟩,
  ⟨1,1,5,true⟩, ⟨2,2,0,true⟩, ⟨5,1,4,false⟩, ⟨2,1,4,false⟩, ⟨0,2,5,false⟩, ⟨4,1,4,false⟩, ⟨2,2,0,true⟩, ⟨5,1,4,false⟩,
  ⟨2,2,0,true⟩, ⟨3,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨4,1,4,true⟩, ⟨2,1,6,false⟩, ⟨5,1,4,true⟩,
  ⟨0,2,4,false⟩, ⟨1,2,0,true⟩, ⟨0,2,4,false⟩, ⟨37,1,4,true⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,2,0,true⟩, ⟨1,1,7,true⟩,
  ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩, ⟨3,1,5,false⟩, ⟨1,1,6,true⟩,
  ⟨4,1,5,false⟩, ⟨2,1,5,false⟩, ⟨3,1,5,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨4,1,5,true⟩, ⟨0,2,5,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,3,2,false⟩, ⟨1,1,1,false⟩,
  ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨3,1,1,false⟩, ⟨3,1,1,false⟩, ⟨3,1,1,false⟩, ⟨2,2,1,false⟩, ⟨4,1,3,true⟩, ⟨1,2,2,true⟩,
  ⟨37,1,1,false⟩, ⟨5,1,2,false⟩, ⟨5,1,2,false⟩, ⟨38,1,1,false⟩, ⟨3,1,1,false⟩, ⟨3,1,1,false⟩, ⟨2,2,1,false⟩, ⟨3,1,1,false⟩,
  ⟨1,2,3,true⟩, ⟨2,2,1,false⟩, ⟨39,1,1,false⟩, ⟨39,1,1,false⟩, ⟨40,1,1,false⟩, ⟨6,1,1,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩,
  ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨4,1,1,false⟩, ⟨1,2,1,true⟩, ⟨0,3,1,false⟩, ⟨4,1,1,false⟩, ⟨5,1,1,false⟩,
  ⟨5,1,1,false⟩, ⟨0,3,2,false⟩, ⟨10,1,1,false⟩, ⟨2,2,1,true⟩, ⟨12,1,1,false⟩, ⟨0,2,2,false⟩, ⟨2,1,1,false⟩, ⟨0,3,1,false⟩,
  ⟨2,1,1,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,2,2,false⟩, ⟨2,1,1,false⟩, ⟨1,2,2,false⟩, ⟨4,1,1,false⟩,
  ⟨0,3,1,false⟩, ⟨4,1,1,false⟩, ⟨0,3,1,false⟩, ⟨4,1,1,false⟩, ⟨0,3,1,false⟩, ⟨3,1,4,true⟩, ⟨15,1,1,false⟩, ⟨16,1,1,false⟩,
  ⟨40,1,2,true⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨3,1,1,true⟩, ⟨3,1,1,true⟩, ⟨5,1,1,false⟩, ⟨1,2,2,true⟩, ⟨0,3,2,false⟩,
  ⟨19,1,1,false⟩, ⟨2,2,1,true⟩, ⟨20,1,1,false⟩, ⟨1,1,5,true⟩, ⟨4,1,2,true⟩, ⟨0,3,2,false⟩, ⟨1,2,1,true⟩, ⟨0,2,5,false⟩,
  ⟨22,1,1,false⟩, ⟨5,1,1,false⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨2,2,1,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨3,1,2,true⟩,
  ⟨10,1,1,true⟩, ⟨2,1,6,false⟩, ⟨20,1,1,true⟩, ⟨1,1,6,true⟩, ⟨27,1,1,false⟩, ⟨1,2,2,true⟩, ⟨38,1,1,true⟩, ⟨0,1,7,false⟩,
  ⟨1,1,7,false⟩, ⟨12,1,1,true⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩,
  ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,4,true⟩, ⟨4,1,1,true⟩, ⟨0,3,1,false⟩, ⟨2,2,1,false⟩, ⟨2,1,3,false⟩,
  ⟨0,2,4,false⟩, ⟨2,1,3,false⟩, ⟨4,1,3,false⟩, ⟨4,1,3,false⟩, ⟨27,1,1,true⟩, ⟨3,1,3,true⟩, ⟨0,3,1,false⟩, ⟨2,2,1,false⟩,
  ⟨0,3,1,false⟩, ⟨1,2,3,true⟩, ⟨0,3,1,false⟩, ⟨3,1,4,true⟩, ⟨31,1,1,false⟩, ⟨15,1,1,true⟩, ⟨39,1,3,true⟩, ⟨0,1,5,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩,
  ⟨2,1,1,true⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩,
  ⟨1,2,1,false⟩, ⟨4,1,5,true⟩, ⟨1,2,1,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨2,2,1,false⟩, ⟨5,1,3,true⟩, ⟨1,2,3,true⟩,
  ⟨2,2,1,false⟩, ⟨1,1,6,true⟩, ⟨4,1,3,true⟩, ⟨2,1,6,true⟩, ⟨5,1,3,true⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,2,1,false⟩,
  ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩,
  ⟨1,1,4,false⟩, ⟨3,1,4,false⟩, ⟨2,2,1,true⟩, ⟨3,1,4,false⟩, ⟨1,1,5,true⟩, ⟨0,3,1,false⟩, ⟨5,1,1,true⟩, ⟨0,3,1,false⟩,
  ⟨0,2,5,false⟩, ⟨0,3,1,false⟩, ⟨3,1,4,true⟩, ⟨2,2,1,true⟩, ⟨4,1,5,true⟩, ⟨2,2,1,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩,
  ⟨1,1,4,true⟩, ⟨0,3,1,false⟩, ⟨2,1,6,false⟩, ⟨0,3,1,false⟩, ⟨0,2,4,false⟩, ⟨2,1,4,true⟩, ⟨0,2,4,false⟩, ⟨37,1,4,true⟩,
  ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨1,1,5,false⟩, ⟨0,2,5,false⟩, ⟨3,1,1,true⟩, ⟨1,1,6,true⟩, ⟨2,2,1,true⟩, ⟨2,1,5,false⟩, ⟨2,2,1,true⟩, ⟨0,1,7,false⟩,
  ⟨0,2,5,false⟩, ⟨4,1,5,true⟩, ⟨0,2,5,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨1,1,7,true⟩,
  ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨3,1,2,false⟩, ⟨3,1,2,false⟩, ⟨3,1,2,false⟩, ⟨4,1,4,true⟩, ⟨1,2,3,true⟩,
  ⟨5,1,3,false⟩, ⟨3,1,2,false⟩, ⟨3,1,2,false⟩, ⟨3,1,2,false⟩, ⟨39,1,2,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩,
  ⟨1,1,3,true⟩, ⟨4,1,2,false⟩, ⟨1,2,2,true⟩, ⟨0,3,2,false⟩, ⟨5,1,2,false⟩, ⟨5,1,2,false⟩, ⟨10,1,2,false⟩, ⟨0,2,3,false⟩,
  ⟨2,1,2,false⟩, ⟨0,3,2,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩, ⟨4,1,2,false⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩,
  ⟨3,1,5,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨3,1,2,true⟩, ⟨5,1,2,false⟩, ⟨1,2,3,true⟩, ⟨19,1,2,false⟩, ⟨1,1,6,true⟩,
  ⟨4,1,3,true⟩, ⟨1,2,2,true⟩, ⟨5,1,2,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨10,1,2,true⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,true⟩,
  ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,5,true⟩, ⟨4,1,2,true⟩, ⟨0,3,2,false⟩, ⟨2,1,4,false⟩, ⟨0,2,5,false⟩, ⟨4,1,4,false⟩,
  ⟨3,1,4,true⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨3,1,5,true⟩, ⟨0,1,6,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,2,2,false⟩,
  ⟨2,1,2,true⟩, ⟨1,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,2,2,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩,
  ⟨5,1,4,true⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩,
  ⟨3,1,5,false⟩, ⟨1,1,6,true⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨3,1,5,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨0,3,2,false⟩,
  ⟨0,2,5,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩,
  ⟨3,1,3,false⟩, ⟨3,1,3,false⟩, ⟨4,1,5,true⟩, ⟨3,1,3,false⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨4,1,3,false⟩,
  ⟨1,2,3,true⟩, ⟨5,1,3,false⟩, ⟨0,2,4,false⟩, ⟨2,1,3,false⟩, ⟨0,2,4,false⟩, ⟨4,1,3,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩,
  ⟨5,1,3,false⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩,
  ⟨1,1,3,true⟩, ⟨1,1,6,true⟩, ⟨4,1,3,true⟩, ⟨2,1,5,false⟩, ⟨3,1,5,true⟩, ⟨0,1,7,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩,
  ⟨0,2,3,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩,
  ⟨0,2,4,false⟩, ⟨3,1,4,false⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨4,1,4,false⟩, ⟨0,2,5,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,2,5,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,6,false⟩
]

theorem cover12_ok : allWitsValid 12 pats12 (sublistsLen 6 (List.range 12)) wits12 = true := by
  decide

/-- Certified upper bound `a(12) ≤ 281` conditional only on forbidden patterns `pats12`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n12 (hforb : AllPatternsForbidden 12 pats12)
    {S : List Pt3} (hS : NoThreeInLine 12 S) : S.length ≤ 281 := by
  have h := upper_bound_of_subset_cover (n := 12) (F := 5) (pats := pats12) (wits := wits12)
    cover12_ok hforb hS
  omega


def pats13 : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 5], [0, 1, 2, 6], [0, 1, 3, 6], [0, 2, 3, 6], [0, 1, 2, 7, 8], [0, 1, 2, 7, 10], [0, 1, 3, 4, 9], [0, 1, 3, 4, 10], [0, 1, 3, 7, 9, 10, 12], [0, 1, 4, 5, 9, 10, 12], [0, 2, 3, 5, 9, 10, 12]]

def wits13 : List PatWit := [
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩,
  ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,0,false⟩, ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨0,3,2,false⟩, ⟨0,4,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩,
  ⟨1,1,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨1,1,0,false⟩, ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,3,1,false⟩,
  ⟨0,3,1,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,4,0,false⟩, ⟨1,1,0,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩,
  ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨1,1,0,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩,
  ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨1,2,2,true⟩, ⟨0,3,2,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨1,3,0,true⟩,
  ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨1,1,5,true⟩, ⟨2,1,0,false⟩, ⟨0,3,2,false⟩, ⟨2,1,0,false⟩, ⟨1,2,1,true⟩,
  ⟨0,2,5,false⟩, ⟨1,2,1,true⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨0,3,2,false⟩, ⟨2,1,0,false⟩,
  ⟨0,3,2,false⟩, ⟨2,1,0,false⟩, ⟨0,3,2,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨2,1,0,false⟩, ⟨0,1,6,false⟩,
  ⟨1,1,6,false⟩, ⟨2,1,6,false⟩, ⟨4,1,0,false⟩, ⟨3,2,0,false⟩, ⟨2,2,1,true⟩, ⟨1,3,0,true⟩, ⟨3,2,0,false⟩, ⟨3,2,0,false⟩,
  ⟨4,1,0,false⟩, ⟨1,1,6,true⟩, ⟨4,1,0,false⟩, ⟨1,3,0,true⟩, ⟨1,2,2,true⟩, ⟨0,2,6,false⟩, ⟨4,1,0,false⟩, ⟨2,1,6,true⟩,
  ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨3,2,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,7,false⟩, ⟨7,1,0,false⟩, ⟨2,2,2,true⟩,
  ⟨7,1,0,false⟩, ⟨1,1,7,true⟩, ⟨8,1,0,false⟩, ⟨2,2,1,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨10,1,2,true⟩,
  ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩,
  ⟨0,4,0,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,4,true⟩,
  ⟨0,3,0,false⟩, ⟨0,3,1,false⟩, ⟨3,2,1,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,2,4,false⟩, ⟨1,2,0,true⟩, ⟨0,4,0,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨5,1,0,false⟩, ⟨1,3,0,false⟩, ⟨1,3,0,false⟩, ⟨2,1,4,true⟩, ⟨0,3,1,false⟩,
  ⟨3,2,1,false⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨1,2,3,true⟩, ⟨6,1,1,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨3,2,1,false⟩,
  ⟨3,2,0,true⟩, ⟨9,1,0,false⟩, ⟨0,4,0,false⟩, ⟨3,2,0,true⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨7,1,3,true⟩, ⟨9,1,0,false⟩,
  ⟨9,1,0,false⟩, ⟨10,1,0,false⟩, ⟨0,1,5,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,3,0,false⟩,
  ⟨2,2,0,true⟩, ⟨2,2,1,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,2,1,false⟩, ⟨1,3,0,false⟩,
  ⟨1,3,0,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,2,1,false⟩, ⟨3,1,0,false⟩,
  ⟨2,2,1,false⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩, ⟨1,2,1,false⟩, ⟨2,2,1,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨2,1,3,true⟩,
  ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨3,2,1,false⟩, ⟨1,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,2,0,true⟩, ⟨0,2,6,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨1,3,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,7,false⟩, ⟨3,2,1,false⟩, ⟨3,1,7,false⟩, ⟨3,2,1,false⟩, ⟨1,1,7,true⟩,
  ⟨11,1,0,false⟩, ⟨1,2,3,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨9,1,3,true⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩,
  ⟨0,4,0,false⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨1,3,0,true⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨1,1,5,true⟩,
  ⟨0,3,1,false⟩, ⟨6,1,1,true⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨0,2,5,false⟩, ⟨1,2,1,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩,
  ⟨6,1,1,true⟩, ⟨2,1,5,true⟩, ⟨3,2,1,true⟩, ⟨0,4,0,false⟩, ⟨3,2,0,true⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨3,2,1,true⟩,
  ⟨12,1,0,false⟩, ⟨3,2,1,true⟩, ⟨7,1,4,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩,
  ⟨2,2,1,true⟩, ⟨1,3,0,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨5,1,1,true⟩, ⟨0,2,4,false⟩, ⟨1,2,0,true⟩, ⟨0,4,0,false⟩,
  ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨0,4,0,false⟩, ⟨2,1,6,true⟩, ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨4,1,6,true⟩, ⟨0,1,7,false⟩,
  ⟨1,1,7,false⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨0,4,0,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨2,2,1,true⟩,
  ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,1,9,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,false⟩, ⟨2,1,5,false⟩, ⟨2,1,5,false⟩, ⟨4,1,1,true⟩,
  ⟨1,1,6,true⟩, ⟨3,2,1,true⟩, ⟨1,3,0,true⟩, ⟨2,2,0,true⟩, ⟨0,2,6,false⟩, ⟨5,1,5,false⟩, ⟨2,1,6,true⟩, ⟨1,3,0,true⟩,
  ⟨1,3,0,true⟩, ⟨4,1,6,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,true⟩, ⟨5,1,5,true⟩, ⟨3,1,7,false⟩, ⟨6,1,5,false⟩,
  ⟨0,2,5,false⟩, ⟨1,2,1,true⟩, ⟨0,2,5,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨3,2,1,true⟩, ⟨1,1,8,true⟩,
  ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,2,6,false⟩, ⟨2,1,6,false⟩, ⟨1,1,7,true⟩,
  ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨1,3,0,true⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩,
  ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨0,4,0,false⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩,
  ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨0,4,0,false⟩, ⟨1,1,0,true⟩,
  ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨1,1,0,true⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩,
  ⟨1,1,3,true⟩, ⟨1,1,3,true⟩, ⟨1,1,3,true⟩, ⟨0,3,0,false⟩, ⟨1,2,2,true⟩, ⟨0,3,2,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨3,2,0,false⟩, ⟨1,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,2,3,false⟩, ⟨3,1,2,false⟩, ⟨0,3,2,false⟩,
  ⟨3,1,2,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩, ⟨3,1,2,false⟩, ⟨1,2,3,false⟩, ⟨2,1,5,true⟩,
  ⟨0,3,2,false⟩, ⟨5,1,2,false⟩, ⟨0,3,2,false⟩, ⟨2,2,2,true⟩, ⟨0,3,2,false⟩, ⟨4,1,5,true⟩, ⟨13,1,0,false⟩, ⟨11,1,0,true⟩,
  ⟨8,1,2,true⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨2,1,3,true⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨3,2,0,false⟩, ⟨1,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨1,2,2,true⟩, ⟨0,2,6,false⟩,
  ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,7,false⟩,
  ⟨9,1,2,true⟩, ⟨2,2,2,true⟩, ⟨12,1,0,true⟩, ⟨1,1,7,true⟩, ⟨13,1,0,true⟩, ⟨1,2,3,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩,
  ⟨1,1,8,false⟩, ⟨9,1,3,true⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨1,1,5,true⟩, ⟨1,2,0,false⟩, ⟨0,3,2,false⟩, ⟨0,4,0,false⟩, ⟨2,2,0,false⟩,
  ⟨0,2,5,false⟩, ⟨3,1,0,true⟩, ⟨2,2,0,false⟩, ⟨2,2,0,false⟩, ⟨3,1,0,true⟩, ⟨1,2,0,false⟩, ⟨0,3,2,false⟩, ⟨0,4,0,false⟩,
  ⟨0,3,2,false⟩, ⟨0,4,0,false⟩, ⟨0,3,2,false⟩, ⟨2,2,0,false⟩, ⟨2,2,0,false⟩, ⟨3,1,0,true⟩, ⟨2,2,0,false⟩, ⟨0,1,6,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩,
  ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,2,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨0,4,0,false⟩, ⟨1,2,0,false⟩, ⟨0,4,0,false⟩,
  ⟨0,4,0,false⟩, ⟨1,1,7,true⟩, ⟨2,2,0,false⟩, ⟨3,1,7,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩,
  ⟨0,4,0,false⟩, ⟨0,1,9,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩,
  ⟨1,1,5,false⟩, ⟨2,1,2,true⟩, ⟨2,1,2,true⟩, ⟨2,1,2,true⟩, ⟨1,1,6,true⟩, ⟨0,3,2,false⟩, ⟨1,3,0,true⟩, ⟨0,3,2,false⟩,
  ⟨0,2,6,false⟩, ⟨0,3,2,false⟩, ⟨2,1,6,true⟩, ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨3,2,0,false⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩,
  ⟨1,1,5,true⟩, ⟨0,3,2,false⟩, ⟨2,2,2,true⟩, ⟨0,3,2,false⟩, ⟨0,2,5,false⟩, ⟨3,1,5,true⟩, ⟨0,2,5,false⟩, ⟨2,1,7,true⟩,
  ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩,
  ⟨1,1,6,false⟩, ⟨0,2,6,false⟩, ⟨2,1,6,false⟩, ⟨1,1,7,true⟩, ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩,
  ⟨0,2,6,false⟩, ⟨1,3,0,true⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩,
  ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨0,4,0,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩,
  ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨0,4,0,false⟩, ⟨2,1,0,true⟩, ⟨0,4,0,false⟩,
  ⟨0,4,0,false⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨2,1,0,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩,
  ⟨0,4,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨6,1,0,true⟩, ⟨1,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,2,4,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨0,4,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩,
  ⟨1,3,0,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨0,4,0,false⟩, ⟨3,2,0,true⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨1,1,7,true⟩,
  ⟨5,1,4,true⟩, ⟨1,2,3,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,1,9,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩,
  ⟨1,1,3,true⟩, ⟨1,1,3,true⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨2,2,0,true⟩, ⟨0,2,6,false⟩, ⟨1,3,0,false⟩,
  ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,1,7,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩,
  ⟨3,1,3,true⟩, ⟨1,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩,
  ⟨6,1,5,true⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,2,6,false⟩,
  ⟨1,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨0,3,0,false⟩, ⟨1,3,0,false⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨0,3,0,false⟩,
  ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩, ⟨0,4,0,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨0,4,0,false⟩,
  ⟨2,1,4,false⟩, ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨4,1,0,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨0,4,0,false⟩, ⟨3,2,0,true⟩,
  ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,2,5,false⟩, ⟨3,1,4,false⟩, ⟨0,2,5,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,4,0,false⟩,
  ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩,
  ⟨0,4,0,false⟩, ⟨1,1,7,true⟩, ⟨1,3,0,true⟩, ⟨1,3,0,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,4,false⟩, ⟨0,4,0,false⟩,
  ⟨0,2,4,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨0,4,0,false⟩, ⟨0,4,0,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,false⟩,
  ⟨0,2,5,false⟩, ⟨2,1,5,false⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨1,3,0,true⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩,
  ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩,
  ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,1,false⟩, ⟨0,1,5,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,3,2,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,3,3,false⟩,
  ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨1,1,1,false⟩, ⟨0,3,2,false⟩, ⟨1,1,1,false⟩,
  ⟨0,3,2,false⟩, ⟨1,1,1,false⟩, ⟨0,3,2,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨1,1,1,false⟩, ⟨0,1,6,false⟩,
  ⟨1,1,6,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩, ⟨1,2,3,true⟩, ⟨0,3,3,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩,
  ⟨2,1,1,false⟩, ⟨1,1,6,true⟩, ⟨2,1,1,false⟩, ⟨0,3,3,false⟩, ⟨1,2,2,true⟩, ⟨0,2,6,false⟩, ⟨2,1,1,false⟩, ⟨2,1,1,false⟩,
  ⟨0,3,3,false⟩, ⟨0,3,3,false⟩, ⟨2,1,1,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,7,false⟩, ⟨3,2,1,false⟩, ⟨2,2,2,true⟩,
  ⟨3,2,1,false⟩, ⟨1,1,7,true⟩, ⟨4,1,1,false⟩, ⟨1,2,3,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨7,1,1,false⟩,
  ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩,
  ⟨1,1,2,true⟩, ⟨1,1,5,true⟩, ⟨0,3,1,false⟩, ⟨0,3,2,false⟩, ⟨3,2,2,false⟩, ⟨0,3,1,false⟩, ⟨0,2,5,false⟩, ⟨1,2,1,true⟩,
  ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨5,1,1,false⟩, ⟨2,1,5,true⟩, ⟨0,3,2,false⟩, ⟨3,2,2,false⟩, ⟨0,3,2,false⟩, ⟨1,2,4,true⟩,
  ⟨0,3,2,false⟩, ⟨3,2,1,true⟩, ⟨9,1,1,false⟩, ⟨3,2,1,true⟩, ⟨7,1,4,true⟩, ⟨0,1,6,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨0,3,1,false⟩, ⟨2,2,1,true⟩, ⟨2,2,2,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨2,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,2,2,false⟩, ⟨1,2,2,false⟩, ⟨2,2,2,false⟩,
  ⟨1,2,2,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,4,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨3,2,2,false⟩, ⟨0,3,1,false⟩,
  ⟨0,3,1,false⟩, ⟨2,2,1,true⟩, ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨3,2,2,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,false⟩, ⟨2,1,2,true⟩,
  ⟨2,1,2,true⟩, ⟨2,1,2,true⟩, ⟨1,1,6,true⟩, ⟨0,3,2,false⟩, ⟨6,1,2,true⟩, ⟨0,3,2,false⟩, ⟨0,2,6,false⟩, ⟨0,3,2,false⟩,
  ⟨2,1,6,true⟩, ⟨3,2,2,true⟩, ⟨3,2,1,true⟩, ⟨3,2,2,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,true⟩, ⟨0,3,2,false⟩,
  ⟨2,2,2,true⟩, ⟨0,3,2,false⟩, ⟨0,2,5,false⟩, ⟨1,2,1,true⟩, ⟨0,2,5,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩,
  ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,2,6,false⟩,
  ⟨2,1,6,false⟩, ⟨1,1,7,true⟩, ⟨3,2,2,true⟩, ⟨2,2,1,true⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨5,1,6,true⟩,
  ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩,
  ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨1,1,1,true⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨1,1,4,true⟩, ⟨0,3,1,false⟩,
  ⟨1,2,3,true⟩, ⟨0,3,3,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨3,2,1,false⟩, ⟨0,2,4,false⟩, ⟨3,1,3,false⟩, ⟨0,3,3,false⟩,
  ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨1,2,4,false⟩, ⟨2,1,6,true⟩, ⟨0,3,3,false⟩, ⟨0,3,3,false⟩, ⟨4,1,6,true⟩, ⟨0,1,7,false⟩,
  ⟨1,1,7,false⟩, ⟨2,1,4,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨3,2,1,false⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨1,2,3,true⟩,
  ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨9,1,3,true⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨1,1,6,true⟩, ⟨1,2,1,false⟩, ⟨0,3,3,false⟩, ⟨2,2,1,false⟩, ⟨0,2,6,false⟩, ⟨2,2,1,false⟩, ⟨1,2,1,false⟩, ⟨0,3,3,false⟩,
  ⟨0,3,3,false⟩, ⟨2,2,1,false⟩, ⟨0,1,7,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩,
  ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,2,1,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨1,2,1,false⟩, ⟨1,1,8,true⟩,
  ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,2,6,false⟩, ⟨2,1,3,true⟩, ⟨1,1,7,true⟩,
  ⟨0,3,3,false⟩, ⟨0,3,3,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨0,3,3,false⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩,
  ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,2,4,false⟩, ⟨1,1,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩, ⟨2,1,1,true⟩, ⟨2,1,1,true⟩,
  ⟨2,1,1,true⟩, ⟨2,1,1,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,true⟩, ⟨0,3,1,false⟩, ⟨0,3,1,false⟩, ⟨6,1,1,true⟩,
  ⟨0,2,5,false⟩, ⟨0,3,1,false⟩, ⟨0,2,5,false⟩, ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨3,2,1,true⟩, ⟨1,1,8,true⟩,
  ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨0,3,1,false⟩,
  ⟨0,3,1,false⟩, ⟨2,2,1,true⟩, ⟨0,3,1,false⟩, ⟨0,1,8,false⟩, ⟨0,2,4,false⟩, ⟨1,2,4,false⟩, ⟨0,2,4,false⟩, ⟨0,1,9,false⟩,
  ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨0,3,1,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,false⟩, ⟨0,2,5,false⟩, ⟨2,1,5,false⟩,
  ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨3,2,1,true⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩,
  ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩,
  ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩,
  ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,2,false⟩, ⟨0,1,6,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨0,3,3,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨1,1,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨1,1,2,false⟩, ⟨0,3,3,false⟩, ⟨0,3,3,false⟩,
  ⟨1,1,2,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨2,1,2,false⟩, ⟨2,1,2,false⟩, ⟨1,2,4,true⟩, ⟨2,1,2,false⟩, ⟨1,1,7,true⟩,
  ⟨2,1,2,false⟩, ⟨1,2,3,true⟩, ⟨2,1,2,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨3,2,2,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩,
  ⟨1,1,3,true⟩, ⟨1,1,3,true⟩, ⟨1,1,6,true⟩, ⟨0,3,2,false⟩, ⟨0,3,3,false⟩, ⟨0,3,2,false⟩, ⟨0,2,6,false⟩, ⟨0,3,2,false⟩,
  ⟨2,1,6,true⟩, ⟨0,3,3,false⟩, ⟨0,3,3,false⟩, ⟨3,2,2,true⟩, ⟨0,1,7,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,3,2,false⟩,
  ⟨2,2,2,true⟩, ⟨0,3,2,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,2,3,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩,
  ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨1,1,6,false⟩, ⟨0,2,6,false⟩,
  ⟨2,1,3,true⟩, ⟨1,1,7,true⟩, ⟨0,3,3,false⟩, ⟨0,3,3,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨0,3,3,false⟩,
  ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨1,1,2,true⟩, ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,true⟩, ⟨0,3,2,false⟩,
  ⟨1,2,4,true⟩, ⟨0,3,2,false⟩, ⟨0,2,5,false⟩, ⟨3,1,4,false⟩, ⟨0,2,5,false⟩, ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩,
  ⟨0,3,2,false⟩, ⟨0,3,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨1,1,7,true⟩, ⟨1,2,2,false⟩, ⟨2,2,2,false⟩, ⟨1,2,2,false⟩, ⟨0,1,8,false⟩, ⟨0,2,2,false⟩, ⟨0,2,2,false⟩,
  ⟨0,2,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,5,false⟩, ⟨1,1,5,false⟩,
  ⟨0,2,5,false⟩, ⟨2,1,2,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩, ⟨0,3,2,false⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨0,3,2,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩,
  ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩, ⟨0,1,3,false⟩,
  ⟨0,1,7,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨1,1,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩,
  ⟨0,2,3,false⟩, ⟨1,1,3,false⟩, ⟨0,1,8,false⟩, ⟨1,1,8,false⟩, ⟨2,1,3,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,6,false⟩,
  ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,4,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,true⟩, ⟨1,1,7,true⟩, ⟨0,3,3,false⟩, ⟨0,3,3,false⟩,
  ⟨2,1,7,true⟩, ⟨0,1,8,false⟩, ⟨0,2,4,false⟩, ⟨0,3,3,false⟩, ⟨0,2,4,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩,
  ⟨1,1,7,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨0,2,3,false⟩, ⟨1,1,3,true⟩, ⟨0,1,8,false⟩, ⟨0,2,6,false⟩,
  ⟨0,3,3,false⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩, ⟨0,1,7,false⟩, ⟨0,2,3,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩,
  ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,2,6,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,4,false⟩,
  ⟨0,1,4,false⟩, ⟨0,1,4,false⟩, ⟨0,1,8,false⟩, ⟨0,2,4,false⟩, ⟨1,1,4,false⟩, ⟨0,2,4,false⟩, ⟨0,1,9,false⟩, ⟨0,1,7,false⟩,
  ⟨0,1,7,false⟩, ⟨0,2,5,false⟩, ⟨1,1,8,true⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩, ⟨0,1,6,false⟩,
  ⟨0,2,4,false⟩, ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩, ⟨0,1,5,false⟩,
  ⟨0,1,9,false⟩, ⟨0,1,8,false⟩, ⟨0,1,7,false⟩, ⟨0,1,6,false⟩
]

theorem cover13_ok : allWitsValid 13 pats13 (sublistsLen 7 (List.range 13)) wits13 = true := by
  decide

/-- Certified upper bound `a(13) ≤ 331` conditional only on forbidden patterns `pats13`
(proved with pure standard Lean axioms, zero `native_decide`, zero `sorry`). -/
theorem ub_n13 (hforb : AllPatternsForbidden 13 pats13)
    {S : List Pt3} (hS : NoThreeInLine 13 S) : S.length ≤ 331 := by
  have h := upper_bound_of_subset_cover (n := 13) (F := 6) (pats := pats13) (wits := wits13)
    cover13_ok hforb hS
  omega

end A399138

