/- F2 split square-zero radical dimension 3: genuinely native finite
   catalog. Every representative is a faithful IMM and every arbitrary
   original finite-dimensional faithful IMM is represented. Distinctness
   uses actual R-linear isomorphism invariants, not arithmetic labels. -/
import SplitThreeDualAcceptance
set_option autoImplicit false
namespace P029.FinalCatalog
open P029.SplitRing P029.NativeCriterion P029.FixedRingIso P029.MarkingOrbits
open P029.ThreeTwoClassification P029.TwoTwoClassification P029.IndependentCount
open P029.OriginalBridge P029.AbstractRepresentation P029.DimensionMiddle
open P029.MiddleCoordinates P029.ExtremeCatalog P029.DualAcceptance P029.ActualIMM
open P029.GenericNecessity
abbrev K := F
abbrev Index := Unit ⊕ (GoodClasses K 2 ⊕ (GoodClasses K 3 ⊕ Unit))

noncomputable def Model : Index→Type
  | .inl _=>R K
  | .inr (.inl a)=>Rep a.out.val
  | .inr (.inr (.inl a))=>Rep a.out.val
  | .inr (.inr (.inr _))=>DualRep K

noncomputable instance modelAdd (i:Index):AddCommGroup (Model i):=by
  rcases i with a|(b|(c|d)) <;> unfold Model <;> infer_instance

noncomputable instance modelModule (i:Index):Module (R K) (Model i):=by
  rcases i with a|(b|(c|d)) <;> unfold Model <;> infer_instance

abbrev Output (M:Type*)[AddCommGroup M][Module (R K) M] :=
  {x:M // ∃ h:H K,∃ y:M,(TrivSqZeroExt.inr h:R K) • y=x}

def outputInvariant {M N:Type*}[AddCommGroup M][Module (R K) M]
    [AddCommGroup N][Module (R K) N](e:M≃ₗ[R K]N):Output M≃Output N where
  toFun z:=⟨e z.val,by
    obtain ⟨h,y,hy⟩:=z.property
    exact ⟨h,e y,by rw [← map_smul,hy]⟩⟩
  invFun z:=⟨e.symm z.val,by
    obtain ⟨h,y,hy⟩:=z.property
    exact ⟨h,e.symm y,by rw [← map_smul,hy]⟩⟩
  left_inv z:=Subtype.ext (e.symm_apply_apply z.val)
  right_inv z:=Subtype.ext (e.apply_symm_apply z.val)

def regularOutputs : Output (R K)≃H K where
  toFun z:=z.val.snd
  invFun h:=⟨TrivSqZeroExt.inr h,⟨h,1,by simp⟩⟩
  left_inv z:=by
    obtain ⟨h,y,hy⟩:=z.property
    have hz:z.val.fst=0:=by
      rw [← hy]
      change ((TrivSqZeroExt.inr h:R K)*y).fst=0
      simp
    apply Subtype.ext
    exact TrivSqZeroExt.ext hz.symm rfl
  right_inv _:=rfl

def middleOutputsProduct {u:Nat}(m:GoodMarks K u):
    letI:=actionModule m.val
    Output (V K u)≃W K:=by
  letI:=actionModule m.val
  exact {
    toFun:=fun z=>z.val.2
    invFun:=fun w=>⟨(0,w),by
      by_cases hw:w=0
      · exact ⟨0,0,by rw [hw]; exact zero_smul (R K) (0:V K u)⟩
      · obtain ⟨h,⟨a,rfl⟩,⟨x,hx⟩,_⟩:=m.property.2.1 w hw
        exact ⟨a,(x,0),by rw [radical_action,hx]⟩⟩
    left_inv:=fun z=>by
      obtain ⟨h,y,hy⟩:=z.property
      have hz:z.val.1=0:=by rw [← hy,radical_action]
      exact Subtype.ext (Prod.ext hz.symm rfl)
    right_inv:=fun _=>rfl }

def middleOutputs {u:Nat}(m:GoodMarks K u):Output (Rep m.val)≃W K:=middleOutputsProduct m

def dualOutputsProduct :
    letI:=nativeAction (dualMark : Marking K (DualTop K) K)
    Output (DualTop K×K)≃K:=by
  letI:=nativeAction (dualMark : Marking K (DualTop K) K)
  exact {
    toFun:=fun z=>z.val.2
    invFun:=fun w=>⟨(0,w),⟨h0,(w • x0,0),dual_radical_image w⟩⟩
    left_inv:=fun z=>by
      obtain ⟨h,y,hy⟩:=z.property
      have hz:z.val.1=0:=by
        rw [← hy,generalAction]
        change (0:K) • y.1=0
        rw [zero_smul]
      exact Subtype.ext (Prod.ext hz.symm rfl)
    right_inv:=fun _=>rfl }

def dualOutputs : Output (DualRep K)≃K:=dualOutputsProduct

def regularTypeEquiv : (R K)≃(K×H K) where
  toFun r:=(r.fst,r.snd)
  invFun z:=⟨z.1,z.2⟩
  left_inv r:=TrivSqZeroExt.ext rfl rfl
  right_inv z:=rfl

theorem card_regular : Nat.card (R K)=16:=by
  rw [Nat.card_congr regularTypeEquiv,Nat.card_prod,Nat.card_fun]
  norm_num [Nat.card_eq_fintype_card,ZMod.card,H]

theorem card_mid {u:Nat}(m:GoodMarks K u):
    Nat.card (Rep m.val)=2^u*4:=by
  change Nat.card (V K u)=_
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun]
  norm_num [Nat.card_eq_fintype_card,ZMod.card]

theorem card_dual : Nat.card (DualRep K)=16:=by
  let e:DualTop K≃ₗ[K] H K:=LinearEquiv.ofFinrankEq _ _ (by simp [DualTop,H])
  change Nat.card (DualTop K×K)=16
  rw [Nat.card_prod,Nat.card_congr e.toEquiv,Nat.card_fun]
  norm_num [Nat.card_eq_fintype_card,ZMod.card,H]

def outputTag : Index→Nat
  | .inl _=>8
  | .inr (.inl _)=>4
  | .inr (.inr (.inl _))=>4
  | .inr (.inr (.inr _))=>2

def sizeTag : Index→Nat
  | .inl _=>16
  | .inr (.inl _)=>16
  | .inr (.inr (.inl _))=>32
  | .inr (.inr (.inr _))=>16

theorem model_output_card (i:Index):Nat.card (Output (Model i))=outputTag i:=by
  rcases i with a|(b|(c|d))
  · exact (Nat.card_congr regularOutputs).trans (by norm_num [outputTag,H,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card])
  · exact (Nat.card_congr (middleOutputs b.out)).trans (by norm_num [outputTag,W,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card])
  · exact (Nat.card_congr (middleOutputs c.out)).trans (by norm_num [outputTag,W,Nat.card_fun,Nat.card_eq_fintype_card,ZMod.card])
  · exact (Nat.card_congr dualOutputs).trans (by norm_num [outputTag,Nat.card_eq_fintype_card,ZMod.card])

theorem model_size_card (i:Index):Nat.card (Model i)=sizeTag i:=by
  rcases i with a|(b|(c|d))
  · exact card_regular
  · exact (card_mid b.out).trans (by norm_num [sizeTag])
  · exact (card_mid c.out).trans (by norm_num [sizeTag])
  · exact card_dual

theorem middle_index_eq {u:Nat}(a b:GoodClasses K u)
    (h:Nonempty (Rep a.out.val≃ₗ[R K] Rep b.out.val)):a=b:=by
  have he:Quotient.mk (goodSetoid K u) a.out=Quotient.mk (goodSetoid K u) b.out:=
    Quotient.sound h
  simpa only [Quotient.out_eq] using he

theorem model_unique (i j:Index):
    Nonempty (Model i≃ₗ[R K] Model j)→i=j:=by
  rintro ⟨e⟩
  have h1:=Nat.card_congr (outputInvariant e)
  have h2:=Nat.card_congr e.toEquiv
  rw [model_output_card,model_output_card] at h1
  rw [model_size_card,model_size_card] at h2
  rcases i with a|(b|(c|d)) <;> rcases j with a'|(b'|(c'|d'))
  all_goals simp [outputTag,sizeTag] at h1 h2
  · cases a; cases a'; rfl
  · exact congrArg Sum.inr (congrArg Sum.inl (middle_index_eq b b' ⟨e⟩))
  · exact congrArg Sum.inr (congrArg Sum.inr (congrArg Sum.inl (middle_index_eq c c' ⟨e⟩)))
  · cases d; cases d'; rfl

theorem middle_accepted {u:Nat}(m:GoodMarks K u)(hu:0<u):
    FaithfulSMul (R K) (Rep m.val) ∧ IsIMM (R K) (Rep m.val):=
  faithful_IMM_realization m.val m.property.1 hu m.property.2.1 m.property.2.2

theorem every_model_accepted (i:Index):
    FaithfulSMul (R K) (Model i) ∧ IsIMM (R K) (Model i):=by
  rcases i with a|(b|(c|d))
  · exact ⟨inferInstanceAs (FaithfulSMul (R K) (R K)),regularIMM⟩
  · exact middle_accepted b.out (by decide)
  · exact middle_accepted c.out (by decide)
  · exact ⟨dual_faithful,dualIMM⟩

theorem index_card : Nat.card Index=107:=by
  letI (u:Nat):Finite (GoodMarks K u):=Finite.of_injective
    (fun m:GoodMarks K u=>(m.val:H K→Rect K u))
    (fun a b h=>Subtype.ext (LinearMap.ext (congrFun h)))
  unfold Index
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,
    binary_two_two_class_count,binary_three_two_class_count]
  norm_num [Nat.card_eq_fintype_card]

variable {M:Type*}[AddCommGroup M][Module K M][Module (R K) M]
  [IsScalarTower K (R K) M][Module.Finite K M][FaithfulSMul (R K) M]

theorem original_exhaustive_catalog (hIMM:IsIMM (R K) M):
    ∃! i:Index,Nonempty (Model i≃ₗ[R K] M):=by
  obtain ⟨U,hU,hi,hl,hK⟩:=actual_IMM_necessary hIMM
  let rho:=restrictedRadical (A (k:=K) (M:=M)) U
  have hd:=all_admissible_dimensions rho hi hK hl
  have hc:∃ i:Index,Nonempty (Model i≃ₗ[R K] M):=by
    rcases hd with ⟨hu,hw⟩|⟨hu,hw⟩|⟨hu,hw⟩|⟨hu,hw⟩
    · exact ⟨Sum.inl (),actual_extreme_regular hIMM hw⟩
    · obtain ⟨m,e⟩|⟨m,e⟩:=actual_middle_class hIMM hw
      · let a:GoodClasses K 2:=Quotient.mk _ m
        have h:FixedIso a.out.val m.val:=Quotient.exact (Quotient.out_eq a)
        obtain ⟨f⟩:=h
        obtain ⟨e⟩:=e
        exact ⟨Sum.inr (Sum.inl a),⟨f.trans e⟩⟩
      · let a:GoodClasses K 3:=Quotient.mk _ m
        have h:FixedIso a.out.val m.val:=Quotient.exact (Quotient.out_eq a)
        obtain ⟨f⟩:=h
        obtain ⟨e⟩:=e
        exact ⟨Sum.inr (Sum.inr (Sum.inl a)),⟨f.trans e⟩⟩
    · obtain ⟨m,e⟩|⟨m,e⟩:=actual_middle_class hIMM hw
      · let a:GoodClasses K 2:=Quotient.mk _ m
        have h:FixedIso a.out.val m.val:=Quotient.exact (Quotient.out_eq a)
        obtain ⟨f⟩:=h
        obtain ⟨e⟩:=e
        exact ⟨Sum.inr (Sum.inl a),⟨f.trans e⟩⟩
      · let a:GoodClasses K 3:=Quotient.mk _ m
        have h:FixedIso a.out.val m.val:=Quotient.exact (Quotient.out_eq a)
        obtain ⟨f⟩:=h
        obtain ⟨e⟩:=e
        exact ⟨Sum.inr (Sum.inr (Sum.inl a)),⟨f.trans e⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())),actual_extreme_dual hIMM hw⟩
  obtain ⟨i,⟨e⟩⟩:=hc
  refine ⟨i,⟨e⟩,?_⟩
  intro j hj
  obtain ⟨e'⟩:=hj
  exact model_unique j i ⟨e'.trans e.symm⟩

#print axioms index_card
#print axioms every_model_accepted
#print axioms model_unique
#print axioms original_exhaustive_catalog
end P029.FinalCatalog
