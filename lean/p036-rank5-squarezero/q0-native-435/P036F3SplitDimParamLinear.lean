import P036F3SplitSmallDimLinear
/- Static proposal only. Parameterize the already native dim4 proper-kernel
   rank-line theorem; no new certificate data or old-proof modifications. -/
noncomputable section
namespace P036F3SplitDimParam
open Module P036F3SplitSmallDim
variable {F V:Type*}[Field F][AddCommGroup V][Module F V][FiniteDimensional F V]

theorem shifted_inverse_pow (R H:End F V)
    (hp:(1+R)*(1+H)=1)(hm:(1+H)*(1+R)=1)(n:Nat):
    H^n=R^n*(-(1+H))^n:=by
  have hH: H=R*(-(1+H)):=by
    rw [mul_neg];exact (shifted_inverse R H hp hm).1
  have hc : (1+H)*R=R*(1+H) := by
    calc
      _=(1+H)*(1+R)-(1+H):=by noncomm_ring
      _=1-(1+H):=by rw [hm]
      _=(1+R)*(1+H)-(1+H):=by rw [hp]
      _=_:=by noncomm_ring
  have hC:Commute R (-(1+H)):=by
    show R*(-(1+H))=(-(1+H))*R
    rw [mul_neg,neg_mul,hc]
  calc _=(R*(-(1+H)))^n := congrArg (fun X:End F V=>X^n) hH
       _=_:=hC.mul_pow n

/-- The next high difference on both opposite two-step maps lives on a
    single line for any finite dimension bound d≥3 and proper common
    invariant K. The d=4 specialization is already independently native. -/
theorem proper_kernel_high_line
    (K:Submodule F V)(C D:End F V)(d:Nat)(hd3:3≤d)
    (hd:finrank F V≤d)(hK:K≠⊤)
    (hc:∀x∈K,C x∈K)(hm:∀x∈K,D x∈K)
    (hc2:∀x,(C^2) x∈K)(hm2:∀x,(D^2) x∈K)
    (hc6:C^6=0)
    (hInvP:(1+rest K C hc)*(1+rest K D hm)=1)
    (hInvM:(1+rest K D hm)*(1+rest K C hc)=1):
    ∃ L:Submodule F K,finrank F L≤1 ∧
      (∀x:V,∃z:L,((z:K):V)=(C^(d-1)) x) ∧
      (∀x:V,∃z:L,((z:K):V)=(D^(d-1)) x):=by
  let R:=rest K C hc
  let H:=rest K D hm
  have hR6:R^6=0:=rest_nil K C hc 6 hc6
  have hk:=Submodule.finrank_lt hK
  by_cases hsmall:finrank F K≤d-2
  · let j:=d-3
    have hdim:finrank F K≤j+1:=by dsimp [j];omega
    have hRj:=nil_shrink R 6 (j+1) hR6 hdim
    let L:=LinearMap.range (R^j)
    refine ⟨L,high_nil_range_le_one R j hRj hdim,?_,?_⟩
    · intro x
      let y:K:=⟨(C^2) x,hc2 x⟩
      refine ⟨⟨(R^j) y,⟨y,rfl⟩⟩,?_⟩
      change (((R^j) y:K):V)=(C^(d-1)) x
      rw [rest_pow,show d-1=j+2 by dsimp [j];omega,pow_add,Module.End.mul_apply]
    · intro x
      let y:K:=⟨(D^2) x,hm2 x⟩
      have hy:(H^j) y∈L:=by
        rw [shifted_inverse_pow R H hInvP hInvM j,Module.End.mul_apply]
        exact ⟨((-((1:End F K)+H))^j) y,rfl⟩
      refine ⟨⟨(H^j) y,hy⟩,?_⟩
      change (((H^j) y:K):V)=(D^(d-1)) x
      rw [rest_pow,show d-1=j+2 by dsimp [j];omega,pow_add,Module.End.mul_apply]
  · let j:=d-2
    have hdim:finrank F K≤j+1:=by dsimp [j];omega
    have hq:=K.finrank_quotient_add_finrank
    have hq1:finrank F (V ⧸ K)≤1:=by omega
    have hc1:=quotient_square_to_zero K C hc hq1 hc2
    have hm1:=quotient_square_to_zero K D hm hq1 hm2
    have hRj:=nil_shrink R 6 (j+1) hR6 hdim
    let L:=LinearMap.range (R^j)
    refine ⟨L,high_nil_range_le_one R j hRj hdim,?_,?_⟩
    · intro x
      let y:K:=⟨C x,hc1 x⟩
      refine ⟨⟨(R^j) y,⟨y,rfl⟩⟩,?_⟩
      change (((R^j) y:K):V)=(C^(d-1)) x
      rw [rest_pow,show d-1=j+1 by dsimp [j];omega,pow_succ,Module.End.mul_apply]
    · intro x
      let y:K:=⟨D x,hm1 x⟩
      have hy:(H^j) y∈L:=by
        rw [shifted_inverse_pow R H hInvP hInvM j,Module.End.mul_apply]
        exact ⟨((-((1:End F K)+H))^j) y,rfl⟩
      refine ⟨⟨(H^j) y,hy⟩,?_⟩
      change (((H^j) y:K):V)=(D^(d-1)) x
      rw [rest_pow,show d-1=j+1 by dsimp [j];omega,pow_succ,Module.End.mul_apply]

end P036F3SplitDimParam
