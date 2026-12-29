import P10SharpWitnessGeneration

/-! UNCOMPILED homogeneous rank-five verification, exact rank and
original structural hypotheses. The factorized identity is literal
nonassociative multiplication, not a finite point check. -/
noncomputable section
namespace P10SharpWitness
open Q0Native
open scoped BigOperators

def shifted(x z:V):V:=m x z-((3/2:ℚ)*weight x) • z
def defect(x:V):V:=m x x-weight x • x
def Hx(x:V)(z:W):W:=x.1 • J z+x.2.1 • A z
def dcol(x:V):W:=
  Hx x ((2*x.1) • x.2.2+(2:ℚ) • Hx x x.2.2+
       (2*x.1*x.2.1) • v+x.2.1^2 • w)+
  (2*x.1^2*x.2.1) • v+(2*x.1*x.2.1^2) • w+
  (2*x.1*x.2.1) • A x.2.2

theorem shiftedOnW(x:V)(z:W):shifted x (liftW z)=liftW (Hx x z):=by
  apply Prod.ext
  · simp [shifted,m,product,liftW,weight,smul_eq_mul]
  · apply Prod.ext
    · simp [shifted,m,product,liftW,weight,smul_eq_mul]
    · funext i;fin_cases i <;>
      simp [shifted,m,product,liftW,weight,Hx,T,J,A,v,w,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem first_shift(x:V):shifted x (defect x)=liftW (dcol x):=by
  apply Prod.ext
  · simp [shifted,defect,m,product,liftW,weight,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [shifted,defect,m,product,liftW,weight,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;>
      simp [shifted,defect,m,product,liftW,weight,Hx,dcol,T,J,A,v,w,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

/-- Exact symbolic coefficient check on all 12 coordinates. Works for
all rational x including weight zero, no interpolation. -/
theorem dcol_kill(x:V):Hx x (Hx x (dcol x))=0:=by
  funext i;fin_cases i <;>
    simp [Hx,dcol,J,A,v,w,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem principal_factored(x:V):shifted x (shifted x (shifted x (defect x)))=0:=by
  rw [first_shift,shiftedOnW,shiftedOnW,dcol_kill,map_zero]

theorem principal5(x:V):
    pp m x 4-((11/2:ℚ)*weight x) • pp m x 3+
      ((45/4:ℚ)*(weight x)^2) • pp m x 2-
      ((81/8:ℚ)*(weight x)^3) • pp m x 1+
      ((27/8:ℚ)*(weight x)^4) • pp m x 0=0:=by
  have h:=principal_factored x
  have he:defect x=pp m x 1-weight x • pp m x 0:=rfl
  rw [he] at h
  simp only [shifted,map_sub,map_smul,smul_sub,smul_smul,←pp_succ] at h
  linear_combination (norm:=module) h

theorem train5:TrainAt m weight 4:=by
  refine ⟨fun i=>if i=3 then -(11/2:ℚ) else if i=2 then 45/4 else if i=1 then -(81/8) else 27/8,?_⟩
  intro x
  have hh:=principal5 x
  rw [pp_zero] at hh
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) hh

theorem no_train_four:¬TrainAt m weight 3:=by
  rintro ⟨c,hc⟩
  have hz:=congrArg (fun x:V=>x.2.2 1) (hc E)
  norm_num [pp,m,product,weight,E,p,n0,T,J,A,v,w,Finset.sum_range_succ,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz

theorem rank_exact:TrainAt m weight 4 ∧ ∀r<4,¬TrainAt m weight r:=by
  refine ⟨train5,?_⟩
  intro r hr h
  have h3:r≤3:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h3
  apply no_train_four
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using h
  | succ k ih=>exact train_succ m weight ih

theorem conditions:Conditions m weight E n0 S:=by
  refine ⟨split,product_comm,?_,?_,?_,?_,generated,⟨4,le_rfl,train5⟩⟩
  · intro x y;rfl
  · intro x hx
    exact ⟨by simp [m,product,hx.1],by simp [m,product,E,p,n0,hx.1,hx.2]⟩
  · intro x hx y hy
    have hx0:x.1=0:=hx
    have hy0:y.1=0:=hy
    exact ⟨by simp [m,product,hx0],by simp [m,product,hx0,hy0]⟩
  · intro x hx y hy
    apply Prod.ext
    · simp [m,product,hx.1]
    · apply Prod.ext
      · simp [m,product,hx.1,hx.2,hy.1,hy.2]
      · simp [m,product,hx.1,hx.2,hy.1,hy.2]

#print axioms dcol_kill
#print axioms principal5
#print axioms rank_exact
#print axioms conditions
end P10SharpWitness
