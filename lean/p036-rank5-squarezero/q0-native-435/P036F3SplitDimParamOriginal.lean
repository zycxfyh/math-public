import P036F3SplitDimParamFilter
import P036F3SplitSmallDimOriginal
/- New bounded-dimension profile, retaining the exact selected split row.
   All old structural facts and whole-common-kernel upper9 are imported. -/
noncomputable section
namespace P036F3SplitDimParam
open Module Q0Native P10NativeChart P10NativeConditionalOriginal P10NativeTrainBridge
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3PointwiseNil P036F3Irreducible P036F3SplitFull P036F3SplitSmallDim
variable {V:Type*}[AddCommGroup V][Module F V]

theorem original_selected_split_param_bound
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    [FiniteDimensional F S](k:Nat)(hk3:3≤k)(hd:finrank F S≤k+1)
    (h:Conditions m ω e N S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p)
    (hshape:∀s:F,(filter k s).length=(2*k+3)+1 ∧ (filter k s).getD (2*k+3) 0=1):
    PlenaryAt m ω (2*k+3):=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω e N S h p hp
  rcases field_cases c.ε with hz|he|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω e N S h (q0_intrinsic ω e h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 (by omega)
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
    by_cases hK:K=⊤
    · have hPlus:ev (c.T+c.A) (Ppoly 2 0)=0:=by
        apply LinearMap.ext
        intro x
        have hx:x∈K:=hK.symm ▸ Submodule.mem_top
        exact hx.1
      have hMinus:ev (c.T-c.A) (Ppoly 2 0)=0:=by
        apply LinearMap.ext
        intro x
        have hx:x∈K:=hK.symm ▸ Submodule.mem_top
        exact hx.2
      exact pad_to m ω h.baric (full_kernel_upper_nine m ω e N S h p hp hpp c he hPlus hMinus)
        (by omega)
    · have hA4:=actual_A4 h c
      obtain ⟨hT,hA,hsideP,hsideM⟩:=common_stable_side c.T c.A hA4 ht0 ht1 htn
      obtain ⟨hCP,hCM,hInv⟩:=common_inverse c.T c.A hT hA
      obtain ⟨hInvP,hInvM⟩:=hInv hCP hCM
      obtain ⟨h0B,hplusB,hminusB⟩:=all_rows14 2 0 c.T c.A hA4 ht0 ht1 htn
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
      have hzero(u:F):(CC c u)^(k+1)=0:=nil_shrink _ 6 (k+1) (h6 u) hd
      have hsix:((c.T-c.A)*(c.T+c.A)-1)^6=0:=split_six_zero _ hplusB
      obtain ⟨L,hL,hP,hM⟩:=proper_kernel_high_line K _ _ (k+1) (by omega) hd hK hCP hCM
        hsideP hsideM hsix hInvP hInvM
      have htP:∃z:L,((z:K):S)=tailN c k 1:=by
        unfold tailN CC
        rw [hBp]
        simpa using hP (G c 1 0)
      have htM:∃z:L,((z:K):S)=tailN c k (-1):=by
        unfold tailN CC
        rw [hBm]
        simpa using hM (G c (-1) 0)
      obtain ⟨s,hs⟩:=tailN_sign c he k hzero hL htP htM
      exact literal_from_filter m ω e N S h p hp hpp c he k (2*k+3) hzero s hs
        (hshape s).1 (hshape s).2
  · exfalso
    apply nonunit m ω e N S h p hp hpp c
    rw [hn];decide

theorem selected_split_dim_five_at_most_eleven
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    [FiniteDimensional F S](hd:finrank F S≤5)
    (h:Conditions m ω e N S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 11:=
  original_selected_split_param_bound m ω e N S 4 (by decide) hd h hRow hIdem shape_five

theorem selected_split_dim_six_at_most_thirteen
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    [FiniteDimensional F S](hd:finrank F S≤6)
    (h:Conditions m ω e N S)
    (hRow:ChosenPrincipalCubic m ω ((0:F)-1) ((2:F)-0) (-(2:F)))
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 13:=
  original_selected_split_param_bound m ω e N S 5 (by decide) hd h hRow hIdem shape_six

#print axioms original_selected_split_param_bound
#print axioms selected_split_dim_five_at_most_eleven
#print axioms selected_split_dim_six_at_most_thirteen
end P036F3SplitDimParam
