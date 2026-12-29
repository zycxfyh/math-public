import RankFiveBaseChangeCore
import RankFiveInvariantTransfer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Basic

namespace RankFiveMatrixBaseChange
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveBaseChangeCore
open scoped Matrix
variable {K L W ι : Type*} [Field K] [Field L]
  [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]

/-- Actual basis coordinates and official scalar matrix homomorphism,
followed by the native matrix–endomorphism algebra equivalence. -/
noncomputable def liftEnd (φ : K→+*L) (b : Module.Basis ι K W) :
    Module.End K W→+*Module.End L (ι→L) :=
  (Matrix.toLinAlgEquiv' : Matrix ι ι L≃ₐ[L]Module.End L (ι→L)).toRingHom.comp
    (φ.mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toRingHom)

theorem liftEnd_smul (φ : K→+*L) (b : Module.Basis ι K W) (c : K) (A : Module.End K W) :
    liftEnd φ b (c • A)=φ c • liftEnd φ b A := by
  unfold liftEnd
  change Matrix.toLinAlgEquiv' (φ.mapMatrix (LinearMap.toMatrixAlgEquiv b (c • A)))=
    φ c • Matrix.toLinAlgEquiv' (φ.mapMatrix (LinearMap.toMatrixAlgEquiv b A))
  rw [map_smul]
  have h (M : Matrix ι ι K) : φ.mapMatrix (c • M)=φ c • φ.mapMatrix M := by
    ext i j
    simp [RingHom.mapMatrix_apply,Matrix.smul_apply,smul_eq_mul]
  rw [h,map_smul]

def liftVec (φ : K→+*L) (b : Module.Basis ι K W) (w : W) : ι→L :=
  fun i=>φ (b.repr w i)

theorem liftVec_zero (φ : K→+*L) (b : Module.Basis ι K W) :
    liftVec φ b 0=0 := by funext i; simp [liftVec]

theorem liftVec_add (φ : K→+*L) (b : Module.Basis ι K W) (x y : W) :
    liftVec φ b (x+y)=liftVec φ b x+liftVec φ b y := by
  funext i
  simp [liftVec,map_add]

theorem liftVec_smul (φ : K→+*L) (b : Module.Basis ι K W) (c : K) (x : W) :
    liftVec φ b (c • x)=φ c • liftVec φ b x := by
  funext i
  simp [liftVec,map_smul,smul_eq_mul,map_mul]

theorem liftVec_injective (φ : K→+*L) (b : Module.Basis ι K W) :
    Function.Injective (liftVec φ b) := by
  intro x y h
  apply b.repr.injective
  ext i
  exact φ.injective (congrFun h i)

theorem liftEnd_vec (φ : K→+*L) (b : Module.Basis ι K W)
    (A : Module.End K W) (w : W) :
    liftEnd φ b A (liftVec φ b w)=liftVec φ b (A w) := by
  funext i
  change (Matrix.toLinAlgEquiv' (φ.mapMatrix (LinearMap.toMatrixAlgEquiv b A))
    (liftVec φ b w)) i=φ (b.repr (A w) i)
  rw [Matrix.toLinAlgEquiv'_apply]
  change (((LinearMap.toMatrix b b A).map φ)*ᵥ (φ ∘ b.repr w)) i =
    φ (b.repr (A w) i)
  rw [←φ.map_mulVec,LinearMap.toMatrix_mulVec_repr]

theorem affine_as_ring (A B : Module.End K W) (a ε b1 b0 : K) :
    Affine A B a ε b1 b0 ↔ ∀β : K,relationExpr A B a ε b1 b0 β=0 := by
  constructor
  · intro h β
    ext w
    change quad (B+β • A) b1 b0
      (((a+(2*ε-1)*β) • A+cross (B+β • A) ε) w)=0
    simpa using h β w
  · intro h β w
    have hh:=congrArg (fun T : Module.End K W=>T w) (h β)
    change quad (B+β • A) b1 b0
      (((a+(2*ε-1)*β) • A+cross (B+β • A) ε) w)=0 at hh
    simpa using hh

theorem four_zero_pow (A : Module.End K W) : FourZero A ↔ A^4=0 := by
  constructor
  · intro h
    ext w
    simpa [pow_succ,Module.End.mul_apply] using h w
  · intro h w
    have hh:=congrArg (fun T : Module.End K W=>T w) h
    simpa [pow_succ,Module.End.mul_apply] using hh

theorem lifted_affine (φ : K→+*L) (b : Module.Basis ι K W)
    (A B : Module.End K W) (a ε b1 b0 : K) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (h : Affine A B a ε b1 b0) :
    Affine (liftEnd φ b A) (liftEnd φ b B) (φ a) (φ ε) (φ b1) (φ b0) :=
  (affine_as_ring _ _ _ _ _ _).mpr
    (relation_base_change φ (liftEnd φ b) (liftEnd_smul φ b) A B a ε b1 b0 hTwo hThree
      ((affine_as_ring A B a ε b1 b0).mp h))

theorem lifted_four_zero (φ : K→+*L) (b : Module.Basis ι K W)
    (A : Module.End K W) (h : FourZero A) : FourZero (liftEnd φ b A) := by
  apply (four_zero_pow _).mpr
  have hh:=congrArg (liftEnd φ b) ((four_zero_pow A).mp h)
  simpa using hh

#print axioms liftEnd_smul
#print axioms liftVec_injective
#print axioms liftEnd_vec
#print axioms affine_as_ring
#print axioms four_zero_pow
#print axioms lifted_affine
#print axioms lifted_four_zero
end RankFiveMatrixBaseChange
