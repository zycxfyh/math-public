import P036F3ChosenAnnihilator
import P036F3SplitDimensionBasic
/- UNCOMPILED split nonzero-root row dimension lower. The old degree-six
   two-step polynomial (X−1)^6 is already actually qualified. Restrict to
   finite-dimensional S and use Mathlib's exact kernel stabilization. -/
noncomputable section
namespace P036F3Irreducible
open Q0Native P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseNil
section Dimension
variable {W:Type*}[AddCommGroup W][Module F W][FiniteDimensional F W]


def splitL3:P:=mul [2,1] (mul [2,1] [2,1])

theorem eval_splitL3 (B:E W):ev B splitL3=(B-1)^3:=by
  have hlin:ev B [2,1]=B-1:=by
    simp [ev,sc,show (2:F)= -1 by decide,sub_eq_add_neg,add_comm]
  rw [splitL3,ev_mul,ev_mul,hlin]
  noncomm_ring

theorem split_six_to_three(B:E W)
    (hd:Module.finrank F W≤3)(h:ev B (rowL14 2 0)=0):
    ev B splitL3=0:=by
  have hEq:eqP (rowL14 2 0) (mul splitL3 splitL3)=true:=by decide
  rw [ev_eqP _ hEq,ev_mul,eval_splitL3] at h
  have hn:(B-1)^6=0:=by
    calc _=(B-1)^3*(B-1)^3:=by noncomm_ring
         _=0:=h
  rw [eval_splitL3,nil_six_dim_three _ hn hd]

theorem split_small_three (T A:E W)(hd:Module.finrank F W≤3)
    (hn:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    ev (T*T) splitL3=0 ∧ ev ((T-A)*(T+A)) splitL3=0 ∧
      ev ((T+A)*(T-A)) splitL3=0:=by
  obtain ⟨h0,h1,h2⟩:=all_rows14 2 0 T A hn hz hp hm
  exact ⟨split_six_to_three _ hd h0,split_six_to_three _ hd h1,split_six_to_three _ hd h2⟩
end Dimension

section Original
variable {V:Type*}[AddCommGroup V][Module F V]
theorem original_split_dim_three_at_most_eight
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    [FiniteDimensional F S]
    (hd:Module.finrank F S≤3)
    (h:Conditions m ω e n S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 8:=
  original_chosen_annihilator m ω e n S h 2 0 hRow hIdem splitL3 8
    (by decide) (by decide) (by decide)
    (fun T A hn hz hp hm=>split_small_three T A hd hn hz hp hm)

theorem original_split_requires_four
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    [FiniteDimensional F S]
    (h:Conditions m ω e n S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p)
    (hHigher:¬PlenaryAt m ω 8):4≤Module.finrank F S:=by
  by_contra! hlt
  exact hHigher (original_split_dim_three_at_most_eight m ω e n S (by omega) h hRow hIdem)
#print axioms original_split_dim_three_at_most_eight
#print axioms original_split_requires_four
end Original
end P036F3Irreducible
