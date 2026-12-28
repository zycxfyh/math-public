/-
Erdos #934 -- finite Lee/involution lifting.
UNCOMPILED candidate. No enumeration of old Cayley graphs, no external
solver, no native_decide. The small source-level by-decide propositions
below are intended to check only the already proved lift cardinalities,
not the graph census or the unbounded extremum.
-/
import AbelianSixCriticalClassificationCandidate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace Erdos934.AbelianSix

section Transfer
variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
  [DecidableEq A] [DecidableEq G]

/-- Radius-two word ball shifted along one specified direction.
    Both signs remain explicit; involutions collapse by actual equality. -/
def liftCover (L : Finset A) (u : A) : Finset A :=
  (ballFin L).biUnion (fun v => {v, v+u, v-u})

/-- Every radius-two image point has an actual lifted radius-two witness.
    No injectivity/surjectivity of the homomorphism is assumed here. -/
theorem lift_ball_image (f : A →+ G) (L : Finset A) {y : G}
    (hy : Ball2 ((L.image f : Finset G) : Set G) y) :
    ∃ v ∈ ballFin L, f v = y := by
  rcases hy with (rfl | hy | ⟨x,hx,z,hz,rfl⟩)
  · exact ⟨0,(mem_ballFin L 0).mpr (Or.inl rfl),map_zero f⟩
  · have h : y ∈ L.image f := hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    exact ⟨v,(mem_ballFin L v).mpr (Or.inr (Or.inl hv)),rfl⟩
  · have h₁ : x ∈ L.image f := hx
    have h₂ : z ∈ L.image f := hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h₂
    exact ⟨u+v,(mem_ballFin L (u+v)).mpr
      (Or.inr (Or.inr ⟨u,hu,v,hv,rfl⟩)),map_add f u v⟩

/-- Same-orientation test for an actual generator entails that all target
    vertices are images of the finite shifted lifted ball, even when
    the target graph is not connected in advance. -/
theorem lifted_cover_surj (f : A →+ G) (L : Finset A) {u : A}
    (hu : u ∈ L) (hc : Covers ((L.image f : Finset G) : Set G)) :
    ∀ x : G, x ∈ (liftCover L u).image f := by
  intro x
  have hfu : f u ∈ ((L.image f : Finset G) : Set G) :=
    Finset.mem_image.mpr ⟨u,hu,rfl⟩
  have h := hc (f u) hfu (f u) hfu x
  change Four _ _ _ _ at h
  unfold Four at h
  rw [show x+f u-f u=x by abel] at h
  rcases h with h | h | h | h
  · obtain ⟨v,hv,hfv⟩ := lift_ball_image f L h
    exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩,hfv⟩
  · obtain ⟨v,hv,hfv⟩ := lift_ball_image f L h
    refine Finset.mem_image.mpr ⟨v-u,Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩,?_⟩
    rw [map_sub,hfv]; abel
  · obtain ⟨v,hv,hfv⟩ := lift_ball_image f L h
    refine Finset.mem_image.mpr ⟨v+u,Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩,?_⟩
    rw [map_add,hfv]; abel
  · obtain ⟨v,hv,hfv⟩ := lift_ball_image f L h
    exact Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨v,hv,by simp⟩,hfv⟩

theorem card_le_lifted_cover [Fintype G] (f : A →+ G) (L : Finset A) {u : A}
    (hu : u ∈ L) (hc : Covers ((L.image f : Finset G) : Set G)) :
    Fintype.card G ≤ (liftCover L u).card := by
  have hsub : (Finset.univ : Finset G) ⊆ (liftCover L u).image f :=
    fun x _ => lifted_cover_surj f L hu hc x
  exact (by simpa using Finset.card_le_card hsub : 
    Fintype.card G ≤ ((liftCover L u).image f).card).trans Finset.card_image_le

end Transfer

section Coefficients
variable {G : Type*} [AddCommGroup G]

/-- Lift Z^p × (Z/2)^r, with actual integer and native ZMod2 coefficients. -/
abbrev Lift (p r : ℕ) := (Fin p → ℤ) × (Fin r → ZMod 2)

def unitInt {p r : ℕ} (i : Fin p) : Lift p r :=
  (fun j => if j=i then 1 else 0, 0)

def unitBit {p r : ℕ} (i : Fin r) : Lift p r :=
  (0, fun j => if j=i then 1 else 0)

def freeGenerators (p r : ℕ) : Finset (Lift p r) :=
  (Finset.univ.biUnion (fun i : Fin p => {unitInt (r:=r) i, -unitInt (r:=r) i})) ∪
    Finset.univ.image (fun j : Fin r => unitBit (p:=p) j)

theorem unitInt_mem (p r : ℕ) (i : Fin p) :
    unitInt (r:=r) i ∈ freeGenerators p r := by
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simp⟩)

theorem unitBit_mem (p r : ℕ) (j : Fin r) :
    unitBit (p:=p) j ∈ freeGenerators p r := by
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩)

/-- Evaluation of a single ZMod2 coordinate is a group homomorphism
    precisely because the target generator is self-inverse. -/
def evalBit (h : G) (hh : h = -h) : ZMod 2 →+ G where
  toFun b := if b=0 then 0 else h
  map_zero' := by simp
  map_add' b c := by
    have h₂ : h+h=0 := (congrArg (fun x => h+x) hh).trans (add_neg_cancel h)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases cases b with rfl | rfl <;> rcases cases c with rfl | rfl <;> simp [h11, h10, h₂]

@[simp] theorem evalBit_zero (h : G) (hh : h = -h) :
    evalBit h hh 0 = 0 := map_zero _

@[simp] theorem evalBit_one (h : G) (hh : h = -h) :
    evalBit h hh 1 = h := by simp [evalBit]

/-- Homomorphic evaluation of all free integer and binary coordinates. -/
def evalLift {p r : ℕ} (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j)) : Lift p r →+ G where
  toFun q := (∑ i, q.1 i • g i) + (∑ j, evalBit (h j) (hh j) (q.2 j))
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zsmul, map_add,
      Finset.sum_add_distrib]
    abel

@[simp] theorem evalLift_int {p r : ℕ} (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j)) (i : Fin p) :
    evalLift g h hh (unitInt (r:=r) i) = g i := by
  change (∑ k, (if k=i then (1:ℤ) else 0) • g k) +
    (∑ j, evalBit (h j) (hh j) 0) = g i
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

@[simp] theorem evalLift_bit {p r : ℕ} (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j)) (i : Fin r) :
    evalLift g h hh (unitBit (p:=p) i) = h i := by
  change (∑ k, (0:ℤ) • g k) +
    (∑ j, evalBit (h j) (hh j) (if j=i then 1 else 0)) = h i
  simp only [zero_zsmul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

variable [DecidableEq G]

/-- The actual finite generator set of these directed pairs and
    involutions. Duplicate coordinates are not counted as generators. -/
def representedGenerators {p r : ℕ} (g : Fin p → G) (h : Fin r → G) : Finset G :=
  (Finset.univ.biUnion (fun i : Fin p => {g i,-(g i)})) ∪ Finset.univ.image h

theorem image_freeGenerators {p r : ℕ} (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j)) :
    (freeGenerators p r).image (evalLift g h hh) = representedGenerators g h := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simp⟩)
      · rw [Finset.mem_singleton] at hi
        subst v
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simp⟩)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,by simp⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_image.mpr ⟨unitInt (r:=r) i,unitInt_mem p r i,by simp⟩
      · rw [Finset.mem_singleton] at hi
        subst x
        refine Finset.mem_image.mpr ⟨-unitInt (r:=r) i,?_,by simp⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,by simp⟩)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨unitBit (p:=p) j,unitBit_mem p r j,by simp⟩

theorem represented_card_le_shift [Fintype G] {p r : ℕ}
    (g : Fin p → G) (h : Fin r → G) (hh : ∀ j, h j = -(h j))
    (hc : Covers ((representedGenerators g h : Finset G) : Set G))
    (u : Lift p r) (hu : u ∈ freeGenerators p r) :
    Fintype.card G ≤ (liftCover (freeGenerators p r) u).card := by
  apply card_le_lifted_cover (evalLift g h hh) _ hu
  rw [image_freeGenerators]
  exact hc

end Coefficients

section ExplicitSmallLiftCards
/- These are finite cardinality identities in the actual coefficient group.
   The integers are unbounded in the type, but the Finset is tiny and exact.
   The theorem never enumerates graphs or restricts the target group's order
   by fiat. Each `decide` compiles to a kernel proof at the stated constant. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_int_1_0 : (liftCover (freeGenerators 1 0) (unitInt 0)).card = 7 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_int_2_0 : (liftCover (freeGenerators 2 0) (unitInt 0)).card = 23 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_int_3_0 : (liftCover (freeGenerators 3 0) (unitInt 0)).card = 51 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_1 : (liftCover (freeGenerators 0 1) (unitBit 0)).card = 2 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_2 : (liftCover (freeGenerators 0 2) (unitBit 0)).card = 4 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_3 : (liftCover (freeGenerators 0 3) (unitBit 0)).card = 8 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_4 : (liftCover (freeGenerators 0 4) (unitBit 0)).card = 14 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_5 : (liftCover (freeGenerators 0 5) (unitBit 0)).card = 22 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_0_6 : (liftCover (freeGenerators 0 6) (unitBit 0)).card = 32 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_1_1 : (liftCover (freeGenerators 1 1) (unitBit 0)).card = 10 := by decide

-- Distinguish the bit shift from the integer shift (which has size 12).
-- The original candidate confused these two exact finite obligations.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
example : (liftCover (freeGenerators 1 1) (unitBit 0)).card ≠ 12 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_1_2 : (liftCover (freeGenerators 1 2) (unitBit 0)).card = 16 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_1_3 : (liftCover (freeGenerators 1 3) (unitBit 0)).card = 24 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_1_4 : (liftCover (freeGenerators 1 4) (unitBit 0)).card = 34 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_2_1 : (liftCover (freeGenerators 2 1) (unitBit 0)).card = 26 := by decide
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lift_bit_2_2 : (liftCover (freeGenerators 2 2) (unitBit 0)).card = 36 := by decide

/- The all-involution degree-four lift bound 14 improves to 8 by
    power-of-two order, but 14 is already strictly below 21 and suffices
    for the extremum.  Do not assert that the shifted source Finset
    itself has cardinal 8. -/

end ExplicitSmallLiftCards

#print axioms card_le_lifted_cover
#print axioms image_freeGenerators
#print axioms represented_card_le_shift
#print axioms lift_int_3_0
#print axioms lift_bit_2_2
end Erdos934.AbelianSix
