import P10SharpFieldGeneration

/-! UNCOMPILED all-field exact homogeneous principal rank. Reuse
the same table, scale c, and actual nonassociative multiplication. -/
noncomputable section
namespace P10SharpField
open Q0Native
open scoped BigOperators
variable {K:Type*}[Field K]
local notation "W"=>WSpace K
local notation "V"=>VSpace K

def shifted(c:K)(x z:V):V:=m c x z-(eps c*weight x) • z
def defect(c:K)(x:V):V:=m c x x-weight x • x
def Hx(c:K)(x:V)(z:W):W:=(c*x.1) • J z+(c*x.2.1) • A z
def dcol(c:K)(x:V):W:=
  Hx c x ((2*c*x.1) • x.2.2+(2:K) • Hx c x x.2.2+
       (2*x.1*x.2.1) • v+x.2.1^2 • w)+
  (2*c*x.1^2*x.2.1) • v+(2*c*x.1*x.2.1^2) • w+
  (2*c^2*x.1*x.2.1) • A x.2.2

theorem shiftedOnW(c:K)(x:V)(z:W):shifted c x (liftW z)=liftW (Hx c x z):=by
  apply Prod.ext
  · simp [shifted,m,product,liftW,weight,smul_eq_mul]
  · apply Prod.ext
    · simp [shifted,m,product,liftW,weight,smul_eq_mul]
    · funext i;fin_cases i <;>
      simp [shifted,m,product,liftW,weight,Hx,T,J,A,v,w,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem first_shift(c:K)(hTwo:(2:K)≠0)(x:V):shifted c x (defect c x)=liftW (dcol c x):=by
  apply Prod.ext
  · simp [shifted,defect,m,product,liftW,weight,smul_eq_mul] <;> ring
  · apply Prod.ext
    · simp [shifted,defect,m,product,liftW,weight,smul_eq_mul] <;> ring
    · funext i;fin_cases i <;>
      simp [shifted,defect,m,product,liftW,weight,Hx,dcol,T,J,A,v,w,eps,
        Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring

theorem dcol_kill(c:K)(x:V):Hx c x (Hx c x (dcol c x))=0:=by
  funext i;fin_cases i <;>
    simp [Hx,dcol,J,A,v,w,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] <;> ring

theorem principal_factored(c:K)(hTwo:(2:K)≠0)(x:V):
    shifted c x (shifted c x (shifted c x (defect c x)))=0:=by
  rw [first_shift c hTwo,shiftedOnW,shiftedOnW,dcol_kill,map_zero]

theorem principal5(c:K)(hTwo:(2:K)≠0)(x:V):
    pp (m c) x 4-((1+3*eps c)*weight x) • pp (m c) x 3+
      ((3*eps c^2+3*eps c)*(weight x)^2) • pp (m c) x 2-
      ((eps c^3+3*eps c^2)*(weight x)^3) • pp (m c) x 1+
      (eps c^3*(weight x)^4) • pp (m c) x 0=0:=by
  have h:=principal_factored c hTwo x
  have he:defect c x=pp (m c) x 1-weight x • pp (m c) x 0:=rfl
  rw [he] at h
  simp only [shifted,map_sub,map_smul,smul_sub,smul_smul,←pp_succ] at h
  linear_combination (norm:=module) h

theorem train5(c:K)(hTwo:(2:K)≠0):TrainAt (m c) weight 4:=by
  refine ⟨fun i=>if i=3 then -(1+3*eps c) else if i=2 then 3*eps c^2+3*eps c else if i=1 then -(eps c^3+3*eps c^2) else eps c^3,?_⟩
  intro x
  have hh:=principal5 c hTwo x
  rw [pp_zero] at hh
  norm_num [Finset.sum_range_succ] <;> linear_combination (norm:=module) hh

theorem principal0(c:K):((pp (m c) E 0).2.2 1)=0:=by
  norm_num [pp,E,p,n0,Pi.add_apply]
theorem principal1(c:K):((pp (m c) E 1).2.2 1)=0:=by
  simp [pp,m,product,weight,E,p,n0,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
theorem principal2(c:K):((pp (m c) E 2).2.2 1)=0:=by
  simp [pp,m,product,weight,E,p,n0,T,J,A,v,w,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
theorem principal3(c:K)(hTwo:(2:K)≠0):((pp (m c) E 3).2.2 1)=2*c^2:=by
  simp [pp,m,product,weight,E,p,n0,T,J,A,v,w,eps,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hTwo] <;> ring

theorem no_train_four(c:K)(hTwo:(2:K)≠0)(hc:c≠0):¬TrainAt (m c) weight 3:=by
  rintro ⟨coeff,hcoeff⟩
  let f:V→ₗ[K]K:={toFun:=fun x=>x.2.2 1,map_add':=by intros;rfl,map_smul':=by intros;rfl}
  have hz:=congrArg f (hcoeff E)
  simp only [map_add,map_sum,map_smul,map_zero,weight_E,one_pow,mul_one] at hz
  have h0:f (pp (m c) E 0)=0:=principal0 c
  have h1:f (pp (m c) E 1)=0:=principal1 c
  have h2:f (pp (m c) E 2)=0:=principal2 c
  have h3:f (pp (m c) E 3)=2*c^2:=principal3 c hTwo
  rw [h3] at hz
  have hs:∑i∈Finset.range 3,coeff i • f (pp (m c) E i)=0:=by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,h2]
    simp
  rw [hs,add_zero] at hz
  exact (mul_ne_zero hTwo (pow_ne_zero 2 hc)) hz

theorem rank_exact(c:K)(hTwo:(2:K)≠0)(hc:c≠0):
    TrainAt (m c) weight 4 ∧ ∀r<4,¬TrainAt (m c) weight r:=by
  refine ⟨train5 c hTwo,?_⟩
  intro r hr h
  have h3:r≤3:=by omega
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le h3
  apply no_train_four c hTwo hc
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using h
  | succ k ih=>exact train_succ (m c) weight ih

theorem conditions(c:K)(hTwo:(2:K)≠0)(hc:c≠0):Conditions (m c) weight E n0 S:=by
  refine ⟨split,product_comm c,?_,?_,?_,?_,generated c hTwo hc,⟨4,le_rfl,train5 c hTwo⟩⟩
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
#print axioms principal5
#print axioms rank_exact
#print axioms conditions
end P10SharpField
