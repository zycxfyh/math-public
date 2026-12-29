import P036F3SplitNineOrbit
/- UNCOMPILED exact rank-nine lower witness. Five linear observations of
   four actual weight-one inputs; no enumeration of the whole ambient. -/
noncomputable section
namespace P036F3SplitNine
open Q0Native
open scoped BigOperators

def Wobs (i:Fin 4):V→ₗ[K]K where
  toFun x:=x.2.2 i
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def x2:V:=(1,0,eu 2)
def x3:V:=(1,0,eu 1)
def x4:V:=(1,0,0)
theorem x2_weight:weight x2=1:=rfl
theorem x3_weight:weight x3=1:=rfl
theorem x4_weight:weight x4=1:=rfl

def obs(i:Nat):K:=
  Wobs 1 (plenary m E i)+2*Wobs 0 (plenary m x2 i)+
    2*Wobs 1 (plenary m x3 i)+weight (plenary m x4 i)+Wobs 0 (plenary m E i)
theorem eState0:plenary m E 0=(1,1,![0,0,0,0]):=by
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState1:plenary m E 1=(1,2,![0,0,0,2]):=by
  change m (plenary m E 0) (plenary m E 0)=_
  rw [eState0,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState2:plenary m E 2=(1,1,![2,2,2,2]):=by
  change m (plenary m E 1) (plenary m E 1)=_
  rw [eState1,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState3:plenary m E 3=(1,2,![2,2,0,0]):=by
  change m (plenary m E 2) (plenary m E 2)=_
  rw [eState2,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState4:plenary m E 4=(1,1,![1,1,0,1]):=by
  change m (plenary m E 3) (plenary m E 3)=_
  rw [eState3,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState5:plenary m E 5=(1,2,![2,0,2,1]):=by
  change m (plenary m E 4) (plenary m E 4)=_
  rw [eState4,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState6:plenary m E 6=(1,1,![1,2,0,0]):=by
  change m (plenary m E 5) (plenary m E 5)=_
  rw [eState5,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState7:plenary m E 7=(1,2,![2,1,0,2]):=by
  change m (plenary m E 6) (plenary m E 6)=_
  rw [eState6,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem eState8:plenary m E 8=(1,1,![2,1,2,2]):=by
  change m (plenary m E 7) (plenary m E 7)=_
  rw [eState7,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State0:plenary m x2 0=(1,0,![0,0,1,0]):=by
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State1:plenary m x2 1=(1,0,![2,0,1,0]):=by
  change m (plenary m x2 0) (plenary m x2 0)=_
  rw [x2State0,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State2:plenary m x2 2=(1,0,![1,0,1,0]):=by
  change m (plenary m x2 1) (plenary m x2 1)=_
  rw [x2State1,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State3:plenary m x2 3=(1,0,![0,0,1,0]):=by
  change m (plenary m x2 2) (plenary m x2 2)=_
  rw [x2State2,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State4:plenary m x2 4=(1,0,![2,0,1,0]):=by
  change m (plenary m x2 3) (plenary m x2 3)=_
  rw [x2State3,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State5:plenary m x2 5=(1,0,![1,0,1,0]):=by
  change m (plenary m x2 4) (plenary m x2 4)=_
  rw [x2State4,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State6:plenary m x2 6=(1,0,![0,0,1,0]):=by
  change m (plenary m x2 5) (plenary m x2 5)=_
  rw [x2State5,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State7:plenary m x2 7=(1,0,![2,0,1,0]):=by
  change m (plenary m x2 6) (plenary m x2 6)=_
  rw [x2State6,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x2State8:plenary m x2 8=(1,0,![1,0,1,0]):=by
  change m (plenary m x2 7) (plenary m x2 7)=_
  rw [x2State7,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State0:plenary m x3 0=(1,0,![0,1,0,0]):=by
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State1:plenary m x3 1=(1,0,![0,2,0,0]):=by
  change m (plenary m x3 0) (plenary m x3 0)=_
  rw [x3State0,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State2:plenary m x3 2=(1,0,![0,1,0,0]):=by
  change m (plenary m x3 1) (plenary m x3 1)=_
  rw [x3State1,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State3:plenary m x3 3=(1,0,![0,2,0,0]):=by
  change m (plenary m x3 2) (plenary m x3 2)=_
  rw [x3State2,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State4:plenary m x3 4=(1,0,![0,1,0,0]):=by
  change m (plenary m x3 3) (plenary m x3 3)=_
  rw [x3State3,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State5:plenary m x3 5=(1,0,![0,2,0,0]):=by
  change m (plenary m x3 4) (plenary m x3 4)=_
  rw [x3State4,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State6:plenary m x3 6=(1,0,![0,1,0,0]):=by
  change m (plenary m x3 5) (plenary m x3 5)=_
  rw [x3State5,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State7:plenary m x3 7=(1,0,![0,2,0,0]):=by
  change m (plenary m x3 6) (plenary m x3 6)=_
  rw [x3State6,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem x3State8:plenary m x3 8=(1,0,![0,1,0,0]):=by
  change m (plenary m x3 7) (plenary m x3 7)=_
  rw [x3State7,square_chart]
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide
theorem p_weight_orbit (i:Nat):weight (plenary m x4 i)=1:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [plenary,conditions.baric,ih,mul_one]
theorem obs_small(i:Nat)(hi:i<8):obs i=0:=by
  have hh:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7:=by omega
  rcases hh with h|h|h|h|h|h|h|h <;> subst i
  · rw [obs,eState0,x2State0,x3State0,p_weight_orbit];decide
  · rw [obs,eState1,x2State1,x3State1,p_weight_orbit];decide
  · rw [obs,eState2,x2State2,x3State2,p_weight_orbit];decide
  · rw [obs,eState3,x2State3,x3State3,p_weight_orbit];decide
  · rw [obs,eState4,x2State4,x3State4,p_weight_orbit];decide
  · rw [obs,eState5,x2State5,x3State5,p_weight_orbit];decide
  · rw [obs,eState6,x2State6,x3State6,p_weight_orbit];decide
  · rw [obs,eState7,x2State7,x3State7,p_weight_orbit];decide
theorem obs8:obs 8=2:=by
  rw [obs,eState8,x2State8,x3State8,p_weight_orbit]
  decide

theorem no_plenary8:¬PlenaryAt m weight 8:=by
  rintro ⟨c,hc⟩
  have h1:=congrArg (Wobs 1) (hc E weight_E)
  have h2:=congrArg (Wobs 0) (hc x2 x2_weight)
  have h3:=congrArg (Wobs 1) (hc x3 x3_weight)
  have h4:=congrArg weight (hc x4 x4_weight)
  have h5:=congrArg (Wobs 0) (hc E weight_E)
  simp only [map_add,map_sum,map_smul,map_zero,smul_eq_mul] at h1 h2 h3 h4 h5
  have hh:obs 8+∑i∈Finset.range 8,c i*obs i=0:=by
    simp only [obs,Finset.sum_range_succ,Finset.sum_range_zero] at h1 h2 h3 h4 h5 ⊢
    linear_combination h1+2*h2+2*h3+h4+h5
  have hz:∑i∈Finset.range 8,c i*obs i=0:=Finset.sum_eq_zero
    (fun i hi=>by rw [obs_small i (Finset.mem_range.mp hi),mul_zero])
  rw [obs8,hz,add_zero] at hh
  exact (by decide : (2:K)≠0) hh

theorem exact9:IsLeast {r:Nat|PlenaryAt m weight r} 9:=by
  refine ⟨upper9,?_⟩
  intro r hr
  change PlenaryAt m weight r at hr
  change 9≤r
  by_contra! hlt
  have hle:r≤8:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hle
  have hp:PlenaryAt m weight (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using hr
    | succ k ih=>exact plenary_succ m weight conditions.baric ih
  exact no_plenary8 (Eq.mp (congrArg (fun i:Nat=>PlenaryAt m weight i) hk.symm) hp)

theorem split_cubic (x:V)(hx:weight x=1):
    (pp m x 4-pp m x 3)-(pp m x 3-pp m x 2)-
      (pp m x 2-pp m x 1)+(pp m x 1-pp m x 0)=0:=by
  have h:=principal5 x
  rw [hx] at h
  simp only [one_pow,mul_one,one_smul] at h
  linear_combination (norm:=module) h

theorem actual_split_exact_nine:
    Conditions m weight E n S ∧ (∃p':V,weight p'=1∧m p' p'=p') ∧
    (∀x:V,weight x=1→(pp m x 4-pp m x 3)-(pp m x 3-pp m x 2)-
      (pp m x 2-pp m x 1)+(pp m x 1-pp m x 0)=0) ∧
    (TrainAt m weight 4∧∀r<4,¬TrainAt m weight r) ∧
    IsLeast {r:Nat|PlenaryAt m weight r} 9:=
  ⟨conditions,⟨p,p_idempotent⟩,split_cubic,rank_exact,exact9⟩

#print axioms no_plenary8
#print axioms exact9
#print axioms actual_split_exact_nine
end P036F3SplitNine
