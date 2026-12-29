import P036F3IrreducibleOriginal
/- UNCOMPILED original-interface reuse. The new generic bridge transports
   a verified three-operator polynomial to the chosen principal cubic. -/
noncomputable section
namespace P036F3Irreducible
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseNil
open P036F3PointwiseChart P036F3PointwiseOriginal
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module F V]

theorem original_chosen_annihilator
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e n:V)(S:Submodule F V)
    (h:Conditions m ω e n S)(p0 p1:F)
    (hRow:ChosenPrincipalCubic m ω (p1-1) (p0-p1) (-p0))
    (hIdem:∃p:V,ω p=1∧m p p=p)
    (L:P)(d:Nat)(hd:5≤d)
    (hlen:(recurrenceCoeffs L).length=d+1)
    (hlast:(recurrenceCoeffs L).getD d 0=1)
    (hB:∀T A:P036F3PointwiseSound.E S,A^4=0→
      ev T (Ppoly p0 p1)*(1-T*T)=0→
      ev (T+A) (Ppoly p0 p1)*(A+1-(T+A)*(T+A))=0→
      ev (T-A) (Ppoly p0 p1)*(-A+1-(T-A)*(T-A))=0→
      ev (T*T) L=0∧ev ((T-A)*(T+A)) L=0∧ev ((T+A)*(T-A)) L=0):
    PlenaryAt m ω d:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω e n S h p hp
  rcases field_cases c.ε with hz|he|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω e n S h (q0_intrinsic ω e h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 hd
  · have hc:=chosen_cubic_chart h (p1-1) (p0-p1) (-p0) hRow hp hpp c
    have hr:=root_scalar c _ _ _ hc (nonunit m ω e n S h p hp hpp c)
    have h1:p1-1+c.ε=p1:=by rw [he];ring
    have h0:p0-p1+c.ε*p1=p0:=by rw [he];ring
    have hOp(u:F):ev (c.T+u • c.A) (Ppoly p0 p1)*(u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
      have hh:=actual_operator c _ _ _ hc hr u
      rw [h1,h0,he,op_eq] at hh
      exact hh
    have ht0:ev c.T (Ppoly p0 p1)*(1-c.T*c.T)=0:=by simpa using hOp 0
    have ht1:ev (c.T+c.A) (Ppoly p0 p1)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by simpa using hOp 1
    have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
    have htn:ev (c.T-c.A) (Ppoly p0 p1)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
      have hh:=hOp (-1)
      rw [hNA] at hh
      simpa [sub_eq_add_neg] using hh
    obtain ⟨hzB,hpos,hneg⟩:=hB c.T c.A (actual_A4 h c) ht0 ht1 htn
    have kill (u:F):ev (B c u) L=0:=by
      rcases field_cases u with hu|hu|hu
      · rw [hu];simpa [B,D] using hzB
      · rw [hu]
        change ev ((c.T+(-1:F) • c.A)*(c.T+(1:F) • c.A)) L=0
        rw [hNA,one_smul,←sub_eq_add_neg]
        exact hpos
      · rw [hu]
        change ev ((c.T+(-(-1:F)) • c.A)*(c.T+(-1:F) • c.A)) L=0
        rw [neg_neg,hNA,one_smul,←sub_eq_add_neg]
        exact hneg
    refine ⟨fun i=>(recurrenceCoeffs L).getD i 0,?_⟩
    intro x hx
    obtain ⟨u,y,rfl⟩:=point_exists ω e n S h.split p hp x hx
    have hh:=chart_annihilator c he hpp h.comm h.Wsquare u y L (kill u)
    rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
    exact hh
  · exfalso
    apply nonunit m ω e n S h p hp hpp c
    rw [hn];decide

#print axioms original_chosen_annihilator
end P036F3Irreducible
