import RankFiveAmbientRank
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RankFiveFieldPolynomial
open RankFiveAmbientRank
open MvPolynomial
open scoped BigOperators Cardinal
noncomputable section
variable {K L ι : Type*} [Field K] [Field L] [Fintype ι]

/-- Five distinct elements exist in every field of characteristic
different from two and three, including the boundary field F5. -/
theorem card_ge_five (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    (5:Cardinal)≤ #K := by
  have h4:(4:K)≠0 := by
    convert mul_ne_zero hTwo hTwo using 1 <;> norm_num
  let f:Fin 5→K:=fun i=>(i.val:K)
  have hi:Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first
      | contradiction
      | exfalso; apply hTwo; linear_combination h
      | exfalso; apply hTwo; linear_combination -h
      | exfalso; apply hThree; linear_combination h
      | exfalso; apply hThree; linear_combination -h
      | exfalso; apply h4; linear_combination h
      | exfalso; apply h4; linear_combination -h
      | exfalso; apply (one_ne_zero : (1:K)≠0); linear_combination h
      | exfalso; apply (one_ne_zero : (1:K)≠0); linear_combination -h
  simpa using Cardinal.lift_mk_le_lift_mk_of_injective hi

def Coeff (K ι:Type*) := ι→ι→ι→K
def vMul (c:Coeff K ι) (x y:ι→K) : ι→K :=
  fun k=>∑ i,∑ j,c i j k*x i*y j

/-- Actual native bilinear operation, without assuming associativity. -/
def coordMul (c:Coeff K ι) : Mul K (ι→K) where
  toFun x:=by
    refine {toFun:=vMul c x, map_add':=?_, map_smul':=?_}
    · intro y z; funext k
      simp only [vMul,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · intro a y; funext k
      simp only [vMul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
  map_add':=by
    intro x y; apply LinearMap.ext; intro z; funext k
    simp only [vMul,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Pi.add_apply,
      mul_add,add_mul,Finset.sum_add_distrib]
  map_smul':=by
    intro a x; apply LinearMap.ext; intro y; funext k
    simp only [vMul,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring

theorem coordMul_apply (c:Coeff K ι) (x y:ι→K) (k:ι) :
    coordMul c x y k=vMul c x y k := rfl

def coordWeight (a:ι→K) : (ι→K)→ₗ[K] K where
  toFun x:=∑ i,a i*x i
  map_add':=by intro x y; simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul':=by
    intro t x
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _; ring

def mapCoeff (φ:K→+*L) (c:Coeff K ι) : Coeff L ι :=
  fun i j k=>φ (c i j k)
def mapWeight (φ:K→+*L) (a:ι→K) : ι→L := fun i=>φ (a i)

/-- The literal coordinates of the homogeneous principal powers, in
the universal polynomial ring: no associative power of an algebra. -/
def symMul (c:Coeff K ι) (x y:ι→MvPolynomial ι K) : ι→MvPolynomial ι K :=
  fun k=>∑ i,∑ j,C (c i j k)*x i*y j
def symWeight (a:ι→K) : MvPolynomial ι K:=∑ i,C (a i)*X i
def symPP (c:Coeff K ι) : ℕ→ι→MvPolynomial ι K
  | 0=>fun i=>X i
  | r+1=>symMul c (fun i=>X i) (symPP c r)
def trainPoly (c:Coeff K ι) (a:ι→K) (b:ℕ→K) (k:ι) :=
  symPP c 4 k+
    ∑ i∈Finset.range 4,C (b i)*(symWeight a)^(4-i)*symPP c i k

theorem symMul_homogeneous (c:Coeff K ι) (x y:ι→MvPolynomial ι K) (r s:ℕ)
    (hx:∀i,(x i).IsHomogeneous r) (hy:∀i,(y i).IsHomogeneous s) (k:ι) :
    (symMul c x y k).IsHomogeneous (r+s) := by
  unfold symMul
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  simpa [mul_assoc] using ((hx i).mul (hy j)).C_mul (c i j k)

theorem symWeight_homogeneous (a:ι→K) : (symWeight a).IsHomogeneous 1 := by
  unfold symWeight
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X (a i) i

theorem symPP_homogeneous (c:Coeff K ι) (n:ℕ) (k:ι) :
    (symPP c n k).IsHomogeneous (n+1) := by
  induction n generalizing k with
  | zero => simpa [symPP] using (isHomogeneous_X (R:=K) k)
  | succ n ih =>
    change (symMul c X (symPP c n) k).IsHomogeneous (n+1+1)
    have hh:=symMul_homogeneous c X (symPP c n) 1 (n+1)
      (fun i=>isHomogeneous_X K i) ih k
    simpa [Nat.add_comm,Nat.add_assoc] using hh

theorem trainPoly_homogeneous (c:Coeff K ι) (a:ι→K) (b:ℕ→K) (k:ι) :
    (trainPoly c a b k).IsHomogeneous 5 := by
  unfold trainPoly
  apply (symPP_homogeneous c 4 k).add
  apply IsHomogeneous.sum
  intro i hi
  have hi':i<4:=Finset.mem_range.mp hi
  have hh:((symWeight a)^(4-i)*symPP c i k).IsHomogeneous (1*(4-i)+(i+1)) :=
    ((symWeight_homogeneous a).pow (4-i)).mul (symPP_homogeneous c i k)
  have hn:1*(4-i)+(i+1)=5:=by omega
  rw [hn] at hh
  simpa [mul_assoc] using hh.C_mul (b i)

theorem eval_symPP (φ:K→+*L) (c:Coeff K ι) (x:ι→L) (n:ℕ) (k:ι) :
    eval₂Hom φ x (symPP c n k)=pp (coordMul (mapCoeff φ c)) x n k := by
  induction n generalizing k with
  | zero => simp [symPP]
  | succ n ih =>
    simp [symPP,symMul,pp_succ,coordMul_apply,vMul,mapCoeff,map_sum,map_mul,ih]

theorem eval_trainPoly (φ:K→+*L) (c:Coeff K ι) (a:ι→K) (b:ℕ→K) (x:ι→L) (k:ι) :
    eval₂Hom φ x (trainPoly c a b k)=
      (pp (coordMul (mapCoeff φ c)) x 4+
       ∑ i∈Finset.range 4,(φ (b i)*(coordWeight (mapWeight φ a) x)^(4-i)) •
          pp (coordMul (mapCoeff φ c)) x i) k := by
  simp [trainPoly,symWeight,coordWeight,mapWeight,map_sum,map_mul,map_pow,
    Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [← coe_eval₂Hom, eval_symPP]

/-- Rank-five homogeneous identities survive arbitrary field extension,
even in the boundary finite field. The original universal identity
is checked at all K-points, then native Mathlib homogeneity proves
zero polynomial, so all L-points follow. -/
theorem train_base_change (φ:K→+*L) (c:Coeff K ι) (a:ι→K)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0)
    (h:RankAtMostFive (coordMul c) (coordWeight a)) :
    RankAtMostFive (coordMul (mapCoeff φ c)) (coordWeight (mapWeight φ a)) := by
  obtain ⟨b,hb⟩:=rank_pad (coordMul c) (coordWeight a) h
  have hz:∀k,trainPoly c a b k=0 := by
    intro k
    apply (trainPoly_homogeneous c a b k).eq_zero_of_forall_eval_eq_zero_of_le_card
    · intro x
      have he:=eval_trainPoly (RingHom.id K) c a b x k
      have hx:=congrFun (hb x) k
      change eval₂Hom (RingHom.id K) x (trainPoly c a b k) = 0
      change eval₂Hom (RingHom.id K) x (trainPoly c a b k) = _ at he
      exact he.trans hx
    · exact card_ge_five hTwo hThree
  refine ⟨4,le_rfl,fun i=>φ (b i),?_⟩
  intro x
  funext k
  rw [←eval_trainPoly φ c a b x k,hz k,map_zero]
  rfl

#print axioms card_ge_five
#print axioms symPP_homogeneous
#print axioms trainPoly_homogeneous
#print axioms eval_trainPoly
#print axioms train_base_change
end
end RankFiveFieldPolynomial
