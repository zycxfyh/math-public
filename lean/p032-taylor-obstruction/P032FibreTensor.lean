/-
The fibre in BCLP 7.1(ii) is actual tensor base change to the residue
field. Convert its equalities to the quotient equalities and maximal
ideal membership used by the low obstruction; no flatness assumed.
-/
module
public import P032StrictProjection
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct

variable {R M : Type} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M]

theorem residue_tmul_iff_fibre (a b : M) :
    ((1 : ResidueField R) ⊗ₜ[R] a = (1 : ResidueField R) ⊗ₜ[R] b) ↔
      fibre (R:=R) a = fibre (R:=R) b := by
  let E := TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)
  have ha : E ((1 : ResidueField R) ⊗ₜ[R] a) = fibre (R:=R) a :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal R) a
  have hb : E ((1 : ResidueField R) ⊗ₜ[R] b) = fibre (R:=R) b :=
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal R) b
  constructor
  · intro h
    exact ha.symm.trans ((congrArg E h).trans hb)
  · intro h
    exact E.injective (ha.trans (h.trans hb.symm))

theorem residue_tmul_difference (a b : M)
    (h : (1 : ResidueField R) ⊗ₜ[R] a = (1 : ResidueField R) ⊗ₜ[R] b) :
    a-b ∈ maximalIdeal R • (⊤ : Submodule R M) :=
  fibre_difference ((residue_tmul_iff_fibre a b).mp h)

end P032Taylor
