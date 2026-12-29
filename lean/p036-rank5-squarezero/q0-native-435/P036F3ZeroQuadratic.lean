import P036F3IrreducibleOriginal
/- The fourth new row P=X². Reuses exactly the custom kernel transfer
   and the chosen-cubic chart rather than copying old proof modules. -/
noncomputable section
namespace P036F3Irreducible
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseNil
section Kernel
variable {R:Type*}[Ring R][Algebra F R]

theorem zero_kernel_small (T A:R)
    (hp:ev (T+A) (Ppoly 0 0)=0)
    (hm:ev (T-A) (Ppoly 0 0)=0)
    (hzero:ev T (Ppoly 0 0)*(1-T*T)=0)(h4:A^4=0):
    ev ((T-A)*(T+A)) [0,0,1]=0 ∧ ev ((T+A)*(T-A)) [0,0,1]=0:=by
  obtain ⟨ha,hq⟩:=kernel_relations 0 0 T A hp hm
  have hz:(sc (0:F):R)=0:=by simp [sc]
  rw [hz,zero_mul,add_zero] at ha
  rw [hz,zero_mul,add_zero,add_zero] at hq
  have hAnti:A*T= -(T*A):=by
    apply eq_neg_of_add_eq_zero_left
    simpa [add_comm] using ha
  have hT:T*T= -(A*A):=eq_neg_of_add_eq_zero_left hq
  have hT4:(T*T)*(T*T)=0:=by
    rw [hT]
    calc _=A^4:=by noncomm_ring
         _=0:=h4
  have hT0:T*T=0:=by
    rw [eval_quad,hz,zero_mul,add_zero,add_zero,mul_sub,mul_one,hT4,sub_zero] at hzero
    exact hzero
  have hA0:A*A=0:=by
    rw [hT0,zero_add] at hq
    exact hq
  have hTA:(T*A)*(T*A)=0:=by
    calc _=T*(A*T)*A:=by noncomm_ring
         _= -(T*T)*(A*A):=by rw [hAnti];noncomm_ring
         _=0:=by rw [hA0,mul_zero]
  have hb1:(T-A)*(T+A)= -(T*A):=by
    calc _=T*T-A*A+T*A-A*T:=by noncomm_ring
         _=(2:R)*(T*A):=by rw [hT0,hA0,hAnti];noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_one_mul]
  have hb2:(T+A)*(T-A)=T*A:=by
    calc _=T*T-A*A-(T*A-A*T):=by noncomm_ring
         _= -(2:R)*(T*A):=by rw [hT0,hA0,hAnti];noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_neg,one_mul]
  have hpoly (X:R):ev X [0,0,1]=X*X:=by simp [ev,sc]
  rw [hb1,hb2,hpoly,hpoly,neg_mul_neg,hTA]
  exact ⟨rfl,rfl⟩
end Kernel

section Transfer
universe u
variable {W:Type u}[AddCommGroup W][Module F W]
def zeroL:P:=mul [0,0,1] (rowFor 0 0).Q
theorem zero_row_annihilation(T A:E W)
    (hzero:ev T (Ppoly 0 0)*(1-T*T)=0)
    (hplus:ev (T+A) (Ppoly 0 0)*(A+1-(T+A)*(T+A))=0)
    (hminus:ev (T-A) (Ppoly 0 0)*(-A+1-(T-A)*(T-A))=0)(h4:A^4=0):
    ev (T*T) zeroL=0 ∧ ev ((T-A)*(T+A)) zeroL=0 ∧ ev ((T+A)*(T-A)) zeroL=0:=by
  apply lift_with_custom_kernel (rowFor 0 0) (rowFor_good 0 0) T A hzero hplus hminus h4
    [0,0,1] [0,1] _ (by decide)
  intro U _ _ Tk Ak hp hm h0 hn
  exact zero_kernel_small Tk Ak hp hm h0 hn
end Transfer

section Original
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseChart P036F3PointwiseOriginal
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module F V]

theorem original_zero_quadratic_eight
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(E N:V)(S:Submodule F V)
    (h:Conditions m ω E N S)
    (hRow:ChosenPrincipalCubic m ω (-1) 0 0)
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 8:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω E N S h p hp
  rcases field_cases c.ε with hz|he|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω E N S h (q0_intrinsic ω E h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 (by decide)
  · have hc:=chosen_cubic_chart h (-1) 0 0 hRow hp hpp c
    have hr:=root_scalar c _ _ _ hc (nonunit m ω E N S h p hp hpp c)
    have hOp (u:F):ev (c.T+u • c.A) (Ppoly 0 0)*(u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
      have hh:=actual_operator c _ _ _ hc hr u
      rw [he,op_eq] at hh
      simpa using hh
    have ht0:ev c.T (Ppoly 0 0)*(1-c.T*c.T)=0:=by simpa using hOp 0
    have ht1:ev (c.T+c.A) (Ppoly 0 0)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by simpa using hOp 1
    have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
    have htn:ev (c.T-c.A) (Ppoly 0 0)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
      have hh:=hOp (-1)
      rw [hNA] at hh
      simpa [sub_eq_add_neg] using hh
    obtain ⟨h0,hpos,hneg⟩:=zero_row_annihilation c.T c.A ht0 ht1 htn (actual_A4 h c)
    have hkill(u:F):ev (B c u) zeroL=0:=by
      rcases field_cases u with hU|hU|hU
      · rw [hU];simpa [B,D] using h0
      · rw [hU]
        change ev ((c.T+(-1:F) • c.A)*(c.T+(1:F) • c.A)) zeroL=0
        rw [hNA,one_smul,←sub_eq_add_neg]
        exact hpos
      · rw [hU]
        change ev ((c.T+(-(-1:F)) • c.A)*(c.T+(-1:F) • c.A)) zeroL=0
        rw [neg_neg,hNA,one_smul,←sub_eq_add_neg]
        exact hneg
    let l:=recurrenceCoeffs zeroL
    have hlen:l.length=9:=by decide
    have hlast:l.getD 8 0=1:=by decide
    refine ⟨fun i=>l.getD i 0,?_⟩
    intro x hx
    obtain ⟨u,y,rfl⟩:=point_exists ω E N S h.split p hp x hx
    have hh:=chart_annihilator c he hpp h.comm h.Wsquare u y zeroL (hkill u)
    change ∑i∈Finset.range l.length,(l.getD i 0) • plenary m (point p N S u y) i=0 at hh
    rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
    exact hh
  · exfalso;apply nonunit m ω E N S h p hp hpp c
    rw [hn];decide

#print axioms zero_kernel_small
#print axioms zero_row_annihilation
#print axioms original_zero_quadratic_eight
end Original
end P036F3Irreducible
