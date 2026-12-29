import P036F3SplitDimParamLinear
import P036F3SplitSmallDimRecurrence
/- Uniform exponent adapter for the actual affine chart, no new enumeration. -/
noncomputable section
namespace P036F3SplitDimParam
open Module Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3SplitFull P036F3SplitSmallDim
variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

def tailN(c:Chart m N p S)(k:Nat)(u:F):S:=((CC c u)^k) (G c u 0)

theorem tailN_zero(c:Chart m N p S)(he:c.ε=1)(k:Nat):tailN c k 0=0:=by
  unfold tailN
  rw [G_zero_formula c he]
  simp

theorem tailN_flip(c:Chart m N p S)(he:c.ε=1)(k:Nat)
    (hzero:∀u:F,(CC c u)^(k+1)=0)(u:F):
    tailN c k (-u)= -D c u (tailN c k u):=by
  have hh:CC c (-u)*D c u=D c u*CC c u:=by
    simp only [CC,B,neg_neg]
    rw [sub_mul,mul_sub,one_mul,mul_one,mul_assoc]
  have hp (i:Nat):(CC c (-u))^i*D c u=D c u*(CC c u)^i:=by
    induction i with
    | zero=>simp
    | succ i ih=>
      calc
        _=CC c (-u)*((CC c (-u))^i*D c u):=by rw [pow_succ']; noncomm_ring
        _=CC c (-u)*(D c u*(CC c u)^i):=by rw [ih]
        _=(CC c (-u)*D c u)*(CC c u)^i:=by noncomm_ring
        _=(D c u*CC c u)*(CC c u)^i:=by rw [hh]
        _=_:=by rw [pow_succ']; noncomm_ring
  have hg:G c (-u) 0= -D c u (G c u 0)-CC c (-u) (sb c u):=by
    rw [G_zero_step c he (-u),G_zero_step c he u,neg_neg]
    simp [CC,B,map_sub,Module.End.mul_apply,Module.End.one_apply,LinearMap.sub_apply,neg_neg]
  have hz:((CC c (-u))^k) (CC c (-u) (sb c u))=0:=by
    change (((CC c (-u))^k)*CC c (-u)) (sb c u)=0
    rw [←pow_succ,hzero,LinearMap.zero_apply]
  have hpa:=LinearMap.congr_fun (hp k) (G c u 0)
  change ((CC c (-u))^k) (D c u (G c u 0))=
    D c u (((CC c u)^k) (G c u 0)) at hpa
  unfold tailN
  rw [hg,map_sub,map_neg,hz,sub_zero,hpa]

/-- Abstract form of the previously valid F3 scalar choice; one global
    scalar works for every parameter u, independent of starting state. -/
theorem common_line_sign {U:Type*}[AddCommGroup U][Module F U]
    (z:F→U)(M:F→Module.End F U)(h0:z 0=0)(hf:∀u:F,z (-u)=M u (z u))
    {K:Submodule F U}{L:Submodule F K}
    [FiniteDimensional F L](hd:finrank F L≤1)
    (hP:∃x:L,((x:K):U)=z 1)(hM:∃x:L,((x:K):U)=z (-1)):
    ∃s:F,∀u:F,z (-u)=s • z u:=by
  have hfM:z 1=M (-1) (z (-1)):=by simpa using hf (-1)
  by_cases hz:z 1=0
  · have hm:z (-1)=0:=by simpa [hz] using hf 1
    refine ⟨1,?_⟩
    intro u
    rcases field_cases u with hu|hu|hu <;> rw [hu] <;> simp [h0,hz,hm]
  · obtain ⟨zp,hzp⟩:=hP
    obtain ⟨zm,hzm⟩:=hM
    have hzp0:zp≠0:=by
      intro h
      apply hz
      rw [←hzp,h]
      rfl
    have hpos:0<finrank F L:=by
      by_contra! hzero
      have hbot:L=⊥:=Submodule.finrank_eq_zero.mp (by omega)
      have hpz:(zp:K)=0:=by simpa [hbot] using zp.property
      exact hzp0 (Subtype.ext hpz)
    obtain ⟨s,hs⟩:=exists_smul_eq_of_finrank_eq_one
      (show finrank F L=1 by omega) hzp0 zm
    have hs':s • z 1=z (-1):=by
      have hh:=congrArg (fun x:L=>((x:K):U)) hs
      change s • (((zp:K):U))=(((zm:K):U)) at hh
      rw [hzp,hzm] at hh
      exact hh
    have hne:s≠0:=by
      intro h
      apply hz
      have hn:z (-1)=0:=by simpa [h] using hs'.symm
      simpa [hn] using hfM
    have hsq:s*s=1:=by
      rcases field_cases s with hs0|hs1|hsn
      · exact (hne hs0).elim
      · rw [hs1];decide
      · rw [hsn];decide
    have hb:s • z (-1)=z 1:=by rw [←hs',smul_smul,hsq,one_smul]
    refine ⟨s,?_⟩
    intro u
    rcases field_cases u with hu|hu|hu
    · rw [hu,neg_zero,h0,smul_zero]
    · rw [hu];exact hs'.symm
    · rw [hu,neg_neg];exact hb.symm

theorem tailN_sign(c:Chart m N p S)(he:c.ε=1)(k:Nat)
    (hzero:∀u:F,(CC c u)^(k+1)=0)
    {K:Submodule F S}{L:Submodule F K}
    [FiniteDimensional F L](hd:finrank F L≤1)
    (hP:∃x:L,((x:K):S)=tailN c k 1)
    (hM:∃x:L,((x:K):S)=tailN c k (-1)):
    ∃s:F,∀u:F,tailN c k (-u)=s • tailN c k u:=
  common_line_sign (tailN c k) (fun u=> -(D c u))
    (tailN_zero c he k) (fun u=>tailN_flip c he k hzero u) hd hP hM
end P036F3SplitDimParam
