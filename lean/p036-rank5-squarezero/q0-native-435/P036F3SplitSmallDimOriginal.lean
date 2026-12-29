import P036F3SplitSmallDimRecurrence
import P036F3SingleZeroTransfer
import P036F3SplitMinimalDim
/- UNCOMPILED. Genuine new chosen split, dim S≤4 upper nine.
   Whole common kernel and dimension≤3 are already verified; only proper K
   dimension≤4 and opposite orbit line are new. -/
noncomputable section
namespace P036F3SplitSmallDim
open Module Q0Native P10NativeChart P10NativeConditionalOriginal P10NativeTrainBridge
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3PointwiseNil P036F3Irreducible P036F3SplitFull
variable {W:Type*}[AddCommGroup W][Module F W][FiniteDimensional F W]

def commonK(T A:E W):Submodule F W :=
  LinearMap.ker (ev (T+A) (Ppoly 2 0)) ⊓
  LinearMap.ker (ev (T-A) (Ppoly 2 0))

theorem eval_split_quad(X:E W):ev X (Ppoly 2 0)=X*X-1:=by
  have h0:(sc (0:F):E W)=0:=by simp [sc]
  have h2:(sc (2:F):E W)=-1:=by simp [sc,show (2:F)=-1 by decide]
  rw [eval_quad,h0,zero_mul,add_zero,h2,sub_eq_add_neg]

theorem eval_side_two(X:E W):ev X [1,1,1]=(X-1)^2:=by
  have hlin:ev X [2,1]=X-1:=by
    simp [ev,sc,show (2:F)=-1 by decide,sub_eq_add_neg,add_comm]
  have heq:eqP [1,1,1] (mul [2,1] [2,1])=true:=by decide
  rw [ev_eqP X heq,ev_mul,hlin,pow_two]

theorem split_six_zero(X:E W)(h:ev X (rowL14 2 0)=0):(X-1)^6=0:=by
  have heq:eqP (rowL14 2 0) (mul splitL3 splitL3)=true:=by decide
  rw [ev_eqP X heq,ev_mul,eval_splitL3] at h
  calc _=(X-1)^3*(X-1)^3:=by noncomm_ring
       _=0:=h

theorem common_stable_side (T A:E W)(h4:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    (∀x∈commonK T A,T x∈commonK T A) ∧
    (∀x∈commonK T A,A x∈commonK T A) ∧
    (∀x:W,((((T-A)*(T+A)-1):E W)^2) x∈commonK T A) ∧
    (∀x:W,((((T+A)*(T-A)-1):E W)^2) x∈commonK T A):=by
  let r:=rowFor 2 0
  have hi:r.p0=2∧r.p1=0:=rowFor_indices 2 0
  have hr:good r=true:=rowFor_good 2 0
  let Mp:=ev (T+A) (Ppoly r.p0 r.p1)
  let Mm:=ev (T-A) (Ppoly r.p0 r.p1)
  let K:=LinearMap.ker Mp ⊓ LinearMap.ker Mm
  have hK:K=commonK T A:=by simp [K,Mp,Mm,commonK,hi.1,hi.2]
  have hz0:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0:=by simpa [hi.1,hi.2] using hz
  have hp0:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0:=by
    simpa [hi.1,hi.2] using hp
  have hm0:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0:=by
    simpa [hi.1,hi.2] using hm
  obtain ⟨hpA,hpT,hpQ0,hpQ1⟩:=dropped_side r hr T A [1,1,1] (by decide) h4 hz0 hp0 hm0
  have hn:(-A)^4=0:=by calc (-A)^4=A^4:=by noncomm_ring
                            _=0:=h4
  obtain ⟨hnA,hnT,hnQ0,hnQ1⟩:=dropped_side r hr T (-A) [1,1,1] (by decide) hn hz0
    (by simpa [sub_eq_add_neg] using hm0) (by simpa using hp0)
  have hmA:Mm*A=(-ev (T-A) aPoly)*Mm:=by
    simpa [Mm,sub_eq_add_neg,mul_neg,neg_mul] using congrArg Neg.neg hnA
  have hmT:Mm*T=ev (T-A) f0poly*Mm:=by simpa [Mm,sub_eq_add_neg] using hnT
  have hmQ0:Mm*ev ((T-A)*(T+A)) [1,1,1]=0:=by
    simpa [Mm,sub_eq_add_neg] using hnQ1
  have hmQ1:Mm*ev ((T+A)*(T-A)) [1,1,1]=0:=by
    simpa [Mm,sub_eq_add_neg] using hnQ0
  rw [←hK]
  refine ⟨stable_common Mp Mm T _ _ hpT hmT,
    stable_common Mp Mm A _ _ hpA hmA,?_,?_⟩
  · have hh:=into_common Mp Mm _ hpQ0 hmQ0
    rw [eval_side_two] at hh
    exact hh
  · have hh:=into_common Mp Mm _ hpQ1 hmQ1
    rw [eval_side_two] at hh
    exact hh

theorem common_inverse (T A:E W)
    (hT:∀x∈commonK T A,T x∈commonK T A)
    (hA:∀x∈commonK T A,A x∈commonK T A):
    let K:=commonK T A
    (∀x∈K,((T-A)*(T+A)-1) x∈K) ∧
    (∀x∈K,((T+A)*(T-A)-1) x∈K) ∧
    ∀ (hp:∀x∈K,((T-A)*(T+A)-1) x∈K)
      (hm:∀x∈K,((T+A)*(T-A)-1) x∈K),
      (1+rest K ((T-A)*(T+A)-1) hp)*(1+rest K ((T+A)*(T-A)-1) hm)=1 ∧
      (1+rest K ((T+A)*(T-A)-1) hm)*(1+rest K ((T-A)*(T+A)-1) hp)=1:=by
  let K:=commonK T A
  have hp(x:W)(hx:x∈K):(T+A) x∈K:=by
    simpa [LinearMap.add_apply] using K.add_mem (hT x hx) (hA x hx)
  have hm(x:W)(hx:x∈K):(T-A) x∈K:=by
    simpa [LinearMap.sub_apply] using K.sub_mem (hT x hx) (hA x hx)
  have hf(x:W)(hx:x∈K):((T-A)*(T+A)-1) x∈K:=by
    simpa [LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply] using
      K.sub_mem (hm _ (hp x hx)) hx
  have hg(x:W)(hx:x∈K):((T+A)*(T-A)-1) x∈K:=by
    simpa [LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply] using
      K.sub_mem (hp _ (hm x hx)) hx
  refine ⟨hf,hg,?_⟩
  intro hpf hgm
  let Pp:=rest K (T+A) hp
  let Pm:=rest K (T-A) hm
  have hpp:Pp^2=1:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [rest_pow,pow_two,Module.End.one_apply]
    have hx:ev (T+A) (Ppoly 2 0) x=0:=x.property.1
    rw [eval_split_quad,LinearMap.sub_apply,Module.End.one_apply] at hx
    exact sub_eq_zero.mp hx
  have hmm:Pm^2=1:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [rest_pow,pow_two,Module.End.one_apply]
    have hx:ev (T-A) (Ppoly 2 0) x=0:=x.property.2
    rw [eval_split_quad,LinearMap.sub_apply,Module.End.one_apply] at hx
    exact sub_eq_zero.mp hx
  have h1:1+rest K ((T-A)*(T+A)-1) hpf=Pm*Pp:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Pp,Pm,LinearMap.add_apply,Submodule.coe_add,Module.End.mul_apply,
      Module.End.one_apply,rest_apply,LinearMap.sub_apply]
    abel
  have h2:1+rest K ((T+A)*(T-A)-1) hgm=Pp*Pm:=by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    simp only [Pp,Pm,LinearMap.add_apply,Submodule.coe_add,Module.End.mul_apply,
      Module.End.one_apply,rest_apply,LinearMap.sub_apply]
    abel
  rw [h1,h2]
  constructor
  · calc _=Pm*Pp^2*Pm:=by noncomm_ring
         _=1:=by rw [hpp,mul_one,←pow_two,hmm]
  · calc _=Pp*Pm^2*Pp:=by noncomm_ring
         _=1:=by rw [hmm,mul_one,←pow_two,hpp]

section Original
variable {V:Type*}[AddCommGroup V][Module F V]
theorem selected_split_dim_four_nine
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    [FiniteDimensional F S](hd:finrank F S≤4)
    (h:Conditions m ω e N S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 9:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω e N S h p hp
  rcases field_cases c.ε with hz|he|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω e N S h (q0_intrinsic ω e h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 (by decide)
  · have hc:=chosen_cubic_chart h ((0:F)-1) ((2:F)-0) (-(2:F)) hRow hp hpp c
    have hr:=root_scalar c _ _ _ hc (nonunit m ω e N S h p hp hpp c)
    have h1:(0:F)-1+c.ε=0:=by rw [he];decide
    have h0:(2:F)-0+c.ε*0=2:=by rw [he];decide
    have hOp(u:F):ev (c.T+u • c.A) (Ppoly 2 0)*
        (u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
      have hh:=actual_operator c _ _ _ hc hr u
      rw [h1,h0,he,op_eq] at hh
      exact hh
    have ht0:ev c.T (Ppoly 2 0)*(1-c.T*c.T)=0:=by simpa using hOp 0
    have ht1:ev (c.T+c.A) (Ppoly 2 0)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by
      simpa using hOp 1
    have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
    have htn:ev (c.T-c.A) (Ppoly 2 0)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
      have hh:=hOp (-1)
      rw [hNA] at hh
      simpa [sub_eq_add_neg] using hh
    let K:=commonK c.T c.A
    by_cases hk:K=⊤
    · have hPlus:ev (c.T+c.A) (Ppoly 2 0)=0:=by
        apply LinearMap.ext
        intro x
        have hx:x∈K:=hk.symm ▸ Submodule.mem_top
        exact hx.1
      have hMinus:ev (c.T-c.A) (Ppoly 2 0)=0:=by
        apply LinearMap.ext
        intro x
        have hx:x∈K:=hk.symm ▸ Submodule.mem_top
        exact hx.2
      exact full_kernel_upper_nine m ω e N S h p hp hpp c he hPlus hMinus
    · have ha4:=actual_A4 h c
      obtain ⟨hT,hA,hsideP,hsideM⟩:=common_stable_side c.T c.A ha4 ht0 ht1 htn
      obtain ⟨hCP,hCM,hInv⟩:=common_inverse c.T c.A hT hA
      obtain ⟨hInvP,hInvM⟩:=hInv hCP hCM
      obtain ⟨h0B,hplusB,hminusB⟩:=all_rows14 2 0 c.T c.A ha4 ht0 ht1 htn
      have hBp:B c 1=(c.T-c.A)*(c.T+c.A):=by
        unfold B D;rw [hNA,one_smul,←sub_eq_add_neg]
      have hBm:B c (-1)=(c.T+c.A)*(c.T-c.A):=by
        unfold B D;rw [neg_neg,hNA,one_smul,←sub_eq_add_neg]
      have hkill(u:F):ev (B c u) (rowL14 2 0)=0:=by
        rcases field_cases u with hu|hu|hu
        · rw [hu];simpa [B,D] using h0B
        · rw [hu,hBp];exact hplusB
        · rw [hu,hBm];exact hminusB
      have h6(u:F):(CC c u)^6=0:=split_six_zero _ (hkill u)
      have h4(u:F):(CC c u)^4=0:=nil_shrink _ 6 4 (h6 u) hd
      have hsix:((c.T-c.A)*(c.T+c.A)-1)^6=0:=split_six_zero _ hplusB
      obtain ⟨L,hL,hP,hM⟩:=proper_kernel_cube_line K _ _ hd hk hCP hCM hsideP hsideM
        hsix hInvP hInvM
      have htP:∃z:L,((z:K):S)=tail c 1:=by
        unfold tail CC;rw [hBp];exact hP (G c 1 0)
      have htM:∃z:L,((z:K):S)=tail c (-1):=by
        unfold tail CC;rw [hBm];exact hM (G c (-1) 0)
      obtain ⟨s,hs⟩:=line_scalar c he h4 hL htP htM
      exact literal_nine_from_flip m ω e N S h p hp hpp c he h4 s hs
  · exfalso
    apply nonunit m ω e N S h p hp hpp c
    rw [hn];decide

#print axioms selected_split_dim_four_nine
end Original
end P036F3SplitSmallDim
