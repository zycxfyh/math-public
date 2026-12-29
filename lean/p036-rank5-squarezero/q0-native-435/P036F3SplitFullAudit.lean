import P036F3SplitFullWitness
import P036F3IrreducibleOriginal
/- Fresh original chosen-split sub-class consumer plus one concrete
   witness satisfying exactly the extra full common-kernel premise. -/
noncomputable section
namespace P036F3SplitFullAudit
open Q0Native P10NativeChart P036F3PointwiseCert P036F3PointwiseSound
open P036F3Irreducible P036F3SplitFull

#check split_operator_powers
#check C_shape
#check C_source
#check even_fourth
#check full_kernel_upper_nine
#check P036F3SplitNine.concreteChart
#check P036F3SplitNine.concrete_kernel
#check P036F3SplitNine.witness_full_kernel_exact_nine
#print axioms split_operator_powers
#print axioms C_shape
#print axioms C_source
#print axioms even_fourth
#print axioms full_kernel_upper_nine
#print axioms P036F3SplitNine.concreteChart
#print axioms P036F3SplitNine.concrete_kernel
#print axioms P036F3SplitNine.witness_full_kernel_exact_nine

theorem chosen_full_kernel_upper_nine {V:Type*}[AddCommGroup V][Module F V]
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    (h:Conditions m ω e N S)
    (_hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (p:V)(hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)(he:c.ε=1)
    (hplus:ev (c.T+c.A) (Ppoly 2 0)=0)
    (hminus:ev (c.T-c.A) (Ppoly 2 0)=0):PlenaryAt m ω 9:=
  full_kernel_upper_nine m ω e N S h p hp hpp c he hplus hminus

open P036F3SplitNine
theorem witness_chosen:
    ChosenPrincipalCubic m weight ((0:K)-1) ((2:K)-0) (-(2:K)):=by
  intro x hx
  have hh:=split_cubic x hx
  have h2:(2:K)=-1:=by decide
  simpa [h2,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hh

theorem concrete_consumer:PlenaryAt m weight 9:=
  chosen_full_kernel_upper_nine m weight E n S conditions witness_chosen
    p p_idempotent.1 p_idempotent.2 concreteChart rfl concrete_kernel.1 concrete_kernel.2

theorem exact_full_kernel_witness:
    Conditions m weight E n S ∧ (weight p=1∧m p p=p) ∧
    ChosenPrincipalCubic m weight ((0:K)-1) ((2:K)-0) (-(2:K)) ∧
    concreteChart.ε=1 ∧
    (ev (concreteChart.T+concreteChart.A) (Ppoly 2 0)=0 ∧
      ev (concreteChart.T-concreteChart.A) (Ppoly 2 0)=0) ∧
    IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  ⟨conditions,p_idempotent,witness_chosen,rfl,concrete_kernel,exact9⟩

/-- Actual concrete control: changing X²−1 to X²+1 changes the value
    on the first basis vector to 2, not zero. -/
theorem mutated_observation:
    W_to_S.symm (ev (concreteChart.T+concreteChart.A) (Ppoly 1 0) (W_to_S (eu 0))) 0=2:=by
  have hz:(sc (0:F):Module.End K S)=0:=by simp [sc]
  have ho:(sc (1:F):Module.End K S)=1:=by simp [sc]
  have he:ev (concreteChart.T+concreteChart.A) (Ppoly 1 0) = 1+1:=by
    rw [eval_quad,hz,zero_mul,add_zero,ho,←pow_two,concrete_plus_square]
  rw [he]
  simp [LinearMap.add_apply,Module.End.one_apply,map_add,eu]
  decide

#print axioms chosen_full_kernel_upper_nine
#print axioms witness_chosen
#print axioms concrete_consumer
#print axioms exact_full_kernel_witness
#print axioms mutated_observation
#check chosen_full_kernel_upper_nine
#check exact_full_kernel_witness
end P036F3SplitFullAudit
