import RangeCore
import Mathlib.Basic.Real.Basic
namespace CubeCover4
open Finset

def vertexBits (v : Fin 16) : Fin 4 → Bool := fun i => v.val.testBit i.val

theorem vertexBits_bijective : Function.Bijective vertexBits := by decide

def coordR (v i : Nat) : ℝ := if v.testBit i then 1 else 0

def realPoint (v : Fin 16) : Fin 4 → ℝ := fun i => coordR v.val i.val

theorem realPoint_cube (v : Fin 16) (i : Fin 4) :
    realPoint v i = 0 ∨ realPoint v i = 1 := by
  simp [realPoint,coordR]

theorem realPoint_surjective_cube (u : Fin 4 → ℝ) (h : ∀ i, u i=0 ∨ u i=1) :
    ∃ v : Fin 16, realPoint v=u := by
  let b : Fin 4 → Bool := fun i => decide (u i=1)
  obtain ⟨v,hv⟩ := vertexBits_bijective.2 b
  refine ⟨v,?_⟩
  funext i
  have hh := congrFun hv i
  change v.val.testBit i.val = decide (u i=1) at hh
  rcases h i with hi|hi <;> simp [realPoint,coordR,hh,hi]

theorem realPoint_injective : Function.Injective realPoint := by
  intro a b h
  apply vertexBits_bijective.1
  funext i
  have hh := congrFun h i
  change (if a.val.testBit i.val then (1:ℝ) else 0)=
    (if b.val.testBit i.val then (1:ℝ) else 0) at hh
  cases ha : a.val.testBit i.val <;> cases hb : b.val.testBit i.val <;>
    simp [vertexBits,ha,hb] at hh ⊢

structure RealPlane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  rhs : ℝ

def RealPlane.valid (p : RealPlane) : Prop :=
  p.a ≠ 0 ∨ p.b ≠ 0 ∨ p.c ≠ 0 ∨ p.d ≠ 0

def RealPlane.eval (p : RealPlane) (v : Fin 16) : ℝ :=
  p.a*coordR v.val 0 + p.b*coordR v.val 1 + p.c*coordR v.val 2 + p.d*coordR v.val 3 - p.rhs

def Plane.toReal (p : Plane) : RealPlane :=
  ⟨p.a,p.b,p.c,p.d,p.rhs⟩

theorem real_valid (p : Plane) (h : nz p=true) : p.toReal.valid := by
  simpa [nz,RealPlane.valid,Plane.toReal,or_assoc] using h

theorem coord_cast (v i : Nat) : ((coord v i : Int) : ℝ) = coordR v i := by
  simp [coord,coordR]

theorem real_eval (p : Plane) (v : Fin 16) :
    p.toReal.eval v = 0 ↔ onPlane p v.val=true := by
  simp only [RealPlane.eval,Plane.toReal,onPlane,decide_eq_true_eq,sub_eq_zero]
  rw [← coord_cast,← coord_cast,← coord_cast,← coord_cast]
  norm_cast

noncomputable def targetMask (S : Finset (Fin 16)) : Nat :=
  bitUnion (S.toList.map (fun v => 2^v.val))

theorem targetMask_bit (S : Finset (Fin 16)) (v : Fin 16) :
    (targetMask S).testBit v.val=true ↔ v∈S := by
  rw [targetMask,union_bit]
  simp [Nat.testBit_two_pow]; exact ⟨fun ⟨a,ha,he⟩ => (Fin.ext he) ▸ ha, fun h => ⟨v,h,rfl⟩⟩

theorem bitUnion_lt (xs : List Nat) (h : ∀ x∈xs, x<2^16) : bitUnion xs<2^16 := by
  induction xs with
  | nil => simp [bitUnion]
  | cons x xs ih =>
    exact Nat.or_lt_two_pow (h x (by simp)) (ih (by intro y hy; exact h y (by simp [hy])))

theorem targetMask_lt (S : Finset (Fin 16)) : targetMask S<65536 := by
  apply bitUnion_lt
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact Nat.pow_lt_pow_right (by decide) v.isLt

def ExactRealCover (S : Finset (Fin 16)) (bound : Nat) : Prop :=
  ∃ ps : List RealPlane, ps.length≤bound ∧ (∀ p∈ps, p.valid) ∧
    ∀ v : Fin 16, v∈S ↔ ∃ p∈ps, p.eval v=0

theorem exactCover_real (S : Finset (Fin 16)) (bound : Nat)
    (h : ExactCover (targetMask S) bound) : ExactRealCover S bound := by
  obtain ⟨ps,hp,hnz,he⟩ := h
  refine ⟨ps.map Plane.toReal,by simpa using hp,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact real_valid q (hnz q hq)
  · intro v
    rw [← targetMask_bit,he _ v.isLt]
    simp [real_eval]

theorem nearFull_exact (v j : Fin 16) :
    (65535 - 2^v.val).testBit j.val = decide (j≠v) := by
  revert v j
  decide

theorem nearFull_target (S : Finset (Fin 16)) :
    nearFull (targetMask S)=true → ∃ v : Fin 16, S=Finset.univ.erase v := by
  intro h
  obtain ⟨k,hk,he⟩ := List.any_eq_true.mp h
  have hk' := List.mem_range.mp hk
  let v : Fin 16 := ⟨k,hk'⟩
  refine ⟨v,?_⟩
  ext j
  rw [← targetMask_bit,of_decide_eq_true he]
  change (65535-2^v.val).testBit j.val=true ↔ j∈Finset.univ.erase v
  rw [nearFull_exact]
  simp
#print axioms vertexBits_bijective
#print axioms realPoint_surjective_cube
#print axioms realPoint_injective
#print axioms exactCover_real
#print axioms nearFull_target
end CubeCover4


