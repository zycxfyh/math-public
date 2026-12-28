/- Native construction of the actual split square-zero R-module.
   This establishes the realization of action matrices and faithfulness,
   not the full isomorphism-orbit count. -/
import SplitThreeNativeCriterionDraft
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.RingHom

set_option autoImplicit false
namespace P029.SplitRing
open P029.NativeCriterion
variable {k : Type*} [Field k] {u : Nat}
abbrev H (k : Type*) := Fin 3 → k
abbrev R (k : Type*) := TrivSqZeroExt k (H k)
abbrev U (k : Type*) (u : Nat) := Fin u → k
abbrev W (k : Type*) := Fin 2 → k
abbrev V (k : Type*) (u : Nat) := U k u × W k

def radicalEnd (h : Rect k u) : Module.End k (V k u) where
  toFun z := (0,h.mulVec z.1)
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' r x := by simp [Matrix.mulVec_smul]

def radicalRepresentation (rho : H k →ₗ[k] Rect k u) :
    H k →ₗ[k] Module.End k (V k u) where
  toFun h := radicalEnd (rho h)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp [radicalEnd, Matrix.add_mulVec]
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    simp [radicalEnd,Matrix.smul_mulVec]

theorem radical_square_zero (rho : H k →ₗ[k] Rect k u) (x y : H k) :
    radicalRepresentation rho x * radicalRepresentation rho y = 0 := by
  apply LinearMap.ext
  intro z
  change (0,(rho x).mulVec 0)=(0,0)
  simp

def actionAlg (rho : H k →ₗ[k] Rect k u) :
    R k →ₐ[k] Module.End k (V k u) :=
  TrivSqZeroExt.liftEquivOfComm ⟨radicalRepresentation rho, radical_square_zero rho⟩

theorem actionAlg_apply (rho : H k →ₗ[k] Rect k u) (r : R k) (z : V k u) :
    actionAlg rho r z=(r.fst • z.1,r.fst • z.2+(rho r.snd).mulVec z.1) := by
  rw [actionAlg,TrivSqZeroExt.liftEquivOfComm_apply,TrivSqZeroExt.lift_def]
  simp [Algebra.ofId_apply,radicalRepresentation,radicalEnd]
  apply Prod.ext <;> simp

abbrev actionModule (rho : H k →ₗ[k] Rect k u) : Module (R k) (V k u) :=
  Module.compHom (V k u) (actionAlg rho).toRingHom

theorem action_formula (rho : H k →ₗ[k] Rect k u) (r : R k) (z : V k u) :
    letI := actionModule rho
    r • z=(r.fst • z.1,r.fst • z.2+(rho r.snd).mulVec z.1) := by
  exact actionAlg_apply rho r z

theorem radical_action (rho : H k →ₗ[k] Rect k u) (h : H k) (z : V k u) :
    letI := actionModule rho
    (TrivSqZeroExt.inr h : R k) • z=(0,(rho h).mulVec z.1) := by
  letI := actionModule rho
  rw [action_formula]
  simp

theorem scalar_action (rho : H k →ₗ[k] Rect k u) (a : k) (z : V k u) :
    letI := actionModule rho
    (TrivSqZeroExt.inl a : R k) • z=a • z := by
  letI := actionModule rho
  rw [action_formula]
  simp
  rfl

theorem action_faithful (rho : H k →ₗ[k] Rect k u)
    (hrho : Function.Injective rho) (hu : 0<u) :
    letI := actionModule rho
    FaithfulSMul (R k) (V k u) := by
  classical
  letI := actionModule rho
  constructor
  intro r s hs
  let j : Fin u := ⟨0,hu⟩
  have h1 := congrArg (fun z : V k u => z.1 j) (hs (Pi.single j 1,0))
  rw [action_formula,action_formula] at h1
  have hfst : r.fst=s.fst := by simpa [Pi.smul_apply,smul_eq_mul] using h1
  have hv : ∀ x : U k u,(rho r.snd).mulVec x=(rho s.snd).mulVec x := by
    intro x
    have he := congrArg Prod.snd (hs (x,0))
    rw [action_formula,action_formula] at he
    simpa using he
  have hmat : rho r.snd=rho s.snd := by
    ext i l
    have he := congrFun (hv (Pi.single l 1)) i
    simpa [Matrix.mulVec_single_one,Matrix.col] using he
  exact TrivSqZeroExt.ext hfst (hrho hmat)

#print axioms radical_square_zero
#print axioms action_formula
#print axioms radical_action
#print axioms scalar_action
#print axioms action_faithful
end P029.SplitRing
