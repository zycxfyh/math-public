import P036F3LiteralOrbit

/-! UNCOMPILED literal recurrence lower certificate from six exact
shift-coordinate observations of the new F3 algebra. -/
noncomputable section
namespace P036F3Literal
open Q0Native
open scoped BigOperators

theorem state0:plenary m E 0=(1,1,![0,0,0,0,0,0]):=by
  apply Prod.ext
  · decide
  · apply Prod.ext
    · decide
    · funext i;fin_cases i <;> decide

theorem state1:plenary m E 1=(1,2,![0,0,0,0,0,1]):=by
  change m (plenary m E 0) (plenary m E 0)=_
  rw [state0,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state2:plenary m E 2=(1,1,![0,0,0,1,1,1]):=by
  change m (plenary m E 1) (plenary m E 1)=_
  rw [state1,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state3:plenary m E 3=(1,2,![0,1,2,1,0,0]):=by
  change m (plenary m E 2) (plenary m E 2)=_
  rw [state2,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state4:plenary m E 4=(1,1,![1,1,0,2,0,2]):=by
  change m (plenary m E 3) (plenary m E 3)=_
  rw [state3,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state5:plenary m E 5=(1,2,![1,0,2,2,2,2]):=by
  change m (plenary m E 4) (plenary m E 4)=_
  rw [state4,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state6:plenary m E 6=(1,1,![1,0,1,0,0,0]):=by
  change m (plenary m E 5) (plenary m E 5)=_
  rw [state5,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state7:plenary m E 7=(1,2,![1,0,2,0,0,1]):=by
  change m (plenary m E 6) (plenary m E 6)=_
  rw [state6,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state8:plenary m E 8=(1,1,![1,0,1,1,1,1]):=by
  change m (plenary m E 7) (plenary m E 7)=_
  rw [state7,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state9:plenary m E 9=(1,2,![1,1,1,1,0,0]):=by
  change m (plenary m E 8) (plenary m E 8)=_
  rw [state8,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state10:plenary m E 10=(1,1,![2,1,1,2,0,2]):=by
  change m (plenary m E 9) (plenary m E 9)=_
  rw [state9,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state11:plenary m E 11=(1,2,![2,0,1,2,2,2]):=by
  change m (plenary m E 10) (plenary m E 10)=_
  rw [state10,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state12:plenary m E 12=(1,1,![2,0,2,0,0,0]):=by
  change m (plenary m E 11) (plenary m E 11)=_
  rw [state11,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

theorem state13:plenary m E 13=(1,2,![2,0,1,0,0,1]):=by
  change m (plenary m E 12) (plenary m E 12)=_
  rw [state12,square_chart]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · decide
    · funext k;fin_cases k <;> decide

def Wobs(i:Fin 6):V→ₗ[K]K where
  toFun x:=x.2.2 i
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem iter_weight(j:ℕ):weight (plenary m E j)=1:=by
  induction j with
  | zero=>exact weight_E
  | succ j ih=>
    rw [plenary,conditions.baric,ih,mul_one]

theorem plenary_comp(x:V)(j i:ℕ):
    plenary m (plenary m x j) i=plenary m x (j+i):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change m (plenary m (plenary m x j) i) (plenary m (plenary m x j) i)=
      m (plenary m x (j+i)) (plenary m x (j+i))
    rw [ih]

theorem no_rank7:¬PlenaryAt m weight 7:=by
  rintro ⟨coeff,hcoeff⟩
  have hz(j:ℕ)(k:Fin 6):
      Wobs k (plenary m E (j+7))+∑i∈Finset.range 7,coeff i • Wobs k (plenary m E (j+i))=0:=by
    have hh:=congrArg (Wobs k) (hcoeff (plenary m E j) (iter_weight j))
    simp only [map_add,map_sum,map_smul,map_zero,plenary_comp] at hh
    exact hh
  have h0:=hz 0 0
  have h1:=hz 1 0
  have h4:=hz 4 0
  have h5:=hz 5 0
  have h6:=hz 6 0
  have h2:=hz 0 2
  norm_num [Finset.sum_range_succ,state0,state1,state2,state3,state4,state5,state6,state7,state8,state9,state10,state11,state12,state13,Wobs,smul_eq_mul] at h0 h1 h4 h5 h6 h2
  have hh:(1:K)=0:=by
    have h3:(3:K)=0:=by decide
    have h6n:(6:K)=0:=by decide
    have h9:(9:K)=0:=by decide
    linear_combination (norm:=ring_nf) h0+h1+h4+h5+h6+h2
    simp only [h3,h6n,h9,mul_zero,neg_zero,sub_zero,add_zero]
  exact one_ne_zero hh

theorem exact8:IsLeast {r:ℕ|PlenaryAt m weight r} 8:=by
  refine ⟨upper8,?_⟩
  intro r hr
  by_contra! h
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show r≤7 by omega)
  have hp:PlenaryAt m weight (r+k):=by
    clear hk
    induction k with
    | zero=>simpa using hr
    | succ k ih=>exact plenary_succ m weight conditions.baric ih
  exact no_rank7 (Eq.mp (congrArg (fun t:ℕ=>PlenaryAt m weight t) hk.symm) hp)

theorem actual_exception:
    Conditions m weight E n S ∧
    (∃e:V,weight e=1∧m e e=e) ∧
    (∀u:K,∀y:W,(m (1,u,y) (1,u,y)).2.1=-u) ∧
    TrainAt m weight 4 ∧(∀r<4,¬TrainAt m weight r) ∧
    IsLeast {r:ℕ|PlenaryAt m weight r} 8 ∧
    A (A (A v))≠0 ∧
    Hx 1 0 (Hx 1 0 ((2:K) • (v+J v)-v))≠0:=by
  exact ⟨conditions,⟨p,p_idempotent.1,p_idempotent.2⟩,
    fun u y=>by rw [square_chart],rank_exact.1,rank_exact.2,exact8,guard_fails,source_constant_fails⟩

#print axioms no_rank7
#print axioms exact8
#print axioms actual_exception
end P036F3Literal
