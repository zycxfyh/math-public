import P036F3EpsilonOriginalEight
import P036F3LiteralExact
namespace P036F3Epsilon
open P036F3PointwiseCert Q0Native
theorem witness_repeated_epsilon : EpsTrainRow P036F3Literal.m P036F3Literal.weight:=by
  intro x hx
  have h:=P036F3Literal.principal5 x
  have h4:(4:F)=1:=by decide
  have h6:(6:F)=0:=by decide
  simp only [hx,one_pow,mul_one,h4,h6,one_smul,zero_smul,add_zero] at h
  linear_combination (norm:=module) h

theorem witness_epsilon_exact_eight :
    Conditions P036F3Literal.m P036F3Literal.weight P036F3Literal.E P036F3Literal.n P036F3Literal.S ∧
    EpsTrainRow P036F3Literal.m P036F3Literal.weight ∧
    (∃p, P036F3Literal.weight p=1∧P036F3Literal.m p p=p) ∧
    IsLeast {r:Nat | PlenaryAt P036F3Literal.m P036F3Literal.weight r} 8:=by
  exact ⟨P036F3Literal.conditions,witness_repeated_epsilon,
    ⟨P036F3Literal.p,P036F3Literal.p_idempotent.1,P036F3Literal.p_idempotent.2⟩,P036F3Literal.exact8⟩
#print axioms witness_repeated_epsilon
#print axioms witness_epsilon_exact_eight
end P036F3Epsilon
