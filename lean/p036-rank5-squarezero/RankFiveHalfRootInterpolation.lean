import RankFiveHalfRootMoments
import RankFiveHalfRootTracePolynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! UNCOMPILED. Finite interpolation and spectral-support closure. The
four grid coordinates per axis are exact degree-three interpolation
nodes, not experimental matrix evaluations. -/
namespace RankFiveHalfRoot
open scoped BigOperators
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
local instance : DecidableEq K := Classical.decEq K

def lagWeight (i : Fin 4) (a : K) : K :=
  ![-(a-1)*(a-2)*(a-3)/6,a*(a-2)*(a-3)/2,
    -a*(a-1)*(a-3)/2,a*(a-1)*(a-2)/6] i

theorem lagWeight_power (a : K) (n : ℕ) (hn : n≤3) :
    (∑ i : Fin 4,lagWeight i a*(i.val:K)^n)=a^n := by
  interval_cases n <;> norm_num [lagWeight,Fin.sum_univ_succ] <;> ring

def gridPoint (a b : K) : Fin 2→K := fun i=>if i=0 then a else b

def evalBi (p : BiPoly K) (a b : K) : K := MvPolynomial.eval (gridPoint a b) p

theorem evalBi_sum (p : BiPoly K) (a b : K) :
    evalBi p a b=∑ m∈p.support,p.coeff m*a^(m 0)*b^(m 1) := by
  rw [evalBi,eval_eq']
  simp [gridPoint,Fin.prod_univ_succ,mul_assoc]

/-- Exact interpolation weights independent of the polynomial p. -/
theorem evalBi_interpolate (p : BiPoly K) (hd : p.totalDegree≤3) (a b : K) :
    evalBi p a b =
      ∑ i : Fin 4,∑ j : Fin 4,
        lagWeight i a*lagWeight j b*evalBi p (i.val:K) (j.val:K) := by
  calc
    _ = ∑ m∈p.support,p.coeff m *
      (∑ i : Fin 4,lagWeight i a*(i.val:K)^(m 0)) *
      (∑ j : Fin 4,lagWeight j b*(j.val:K)^(m 1)) := by
      rw [evalBi_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have h0 := (degreeOf_le_iff.mp ((degreeOf_le_totalDegree p 0).trans hd)) m hm
      have h1 := (degreeOf_le_iff.mp ((degreeOf_le_totalDegree p 1).trans hd)) m hm
      rw [lagWeight_power a _ h0,lagWeight_power b _ h1]
    _ = _ := by
      simp_rw [evalBi_sum,Finset.mul_sum,Finset.sum_mul]
      conv_lhs => arg 2; intro m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro m _
      ring

/-- Count multiplicity on any finite superset of the actual multiset
support, then remove the zero point for positive powers. -/
theorem multiset_power_sum_on_nonzero (s : Multiset K) (U : Finset K)
    (hs : s.toFinset⊆U) (n : ℕ) (hn : n≠0) :
    (s.map (fun x=>x^n)).sum =
      ∑ x∈U.erase 0,(s.count x:K)*x^n := by
  classical
  calc
    _ = ∑ x∈s.toFinset,(s.count x:K)*x^n := by
      simpa only [nsmul_eq_mul] using Finset.sum_multiset_map_count s (fun x=>x^n)
    _ = ∑ x∈U,(s.count x:K)*x^n := by
      apply Finset.sum_subset hs
      intro x _ hx
      have hz : s.count x=0 := Multiset.count_eq_zero_of_notMem
        (fun hh=>hx (Multiset.mem_toFinset.mpr hh))
      simp [hz]
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.erase_subset 0 U)
      intro x hx hnot
      have hx0 : x=0 := by
        by_contra h
        exact hnot (Finset.mem_erase.mpr ⟨h,hx⟩)
      simp [hx0,zero_pow hn]

/-- Every distinct eigenvalue in a family with bounded-degree trace
polynomials belongs to the finite union of the sixteen grid spectra.
The all-powers trace identity is an actual spectral-data interface. -/
theorem spectral_support_finite
    (p : ℕ→BiPoly K) (s : K→K→Multiset K)
    (hdeg : ∀ n≥2,(p n).totalDegree≤3)
    (ht : ∀ a b n,evalBi (p n) a b=( (s a b).map (fun x=>x^n)).sum) :
    ∃ S : Finset K,∀ a b x,x∈s a b → x∈S := by
  classical
  let S : Finset K := insert 0
    (Finset.univ.biUnion (fun i : Fin 4 =>
      Finset.univ.biUnion (fun j : Fin 4 => (s (i.val:K) (j.val:K)).toFinset)))
  have hS0 : (0:K)∈S := Finset.mem_insert_self _ _
  have hg (i j : Fin 4) : (s (i.val:K) (j.val:K)).toFinset⊆S := by
    intro x hx
    apply Finset.mem_insert_of_mem
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩⟩
  refine ⟨S,?_⟩
  intro a b x hx
  by_contra hnot
  have hx0 : x≠0 := fun h=>hnot (h.symm ▸ hS0)
  let U := S∪(s a b).toFinset
  let V := U.erase 0
  let c (z:K) := ((s a b).count z:K)-
    ∑ i : Fin 4,∑ j : Fin 4,
      lagWeight i a*lagWeight j b*((s (i.val:K) (j.val:K)).count z:K)
  have hV (z:K) (hz:z∈V) : z≠0 := (Finset.mem_erase.mp hz).1
  have hsum (n : ℕ) (hn:n≠0) :
      ((s a b).map (fun z=>z^n)).sum =
        ∑ z∈V,((s a b).count z:K)*z^n :=
    multiset_power_sum_on_nonzero (s a b) U Finset.subset_union_right n hn
  have hsumg (i j : Fin 4) (n : ℕ) (hn:n≠0) :
      ((s (i.val:K) (j.val:K)).map (fun z=>z^n)).sum =
        ∑ z∈V,((s (i.val:K) (j.val:K)).count z:K)*z^n :=
    multiset_power_sum_on_nonzero _ U ((hg i j).trans Finset.subset_union_left) n hn
  have hm (n : ℕ) :
      (∑ z∈V,c z*z^(2+n))=0 := by
    let k:=2+n
    have hk : k≠0 := by dsimp [k]; omega
    change (∑ z∈V,c z*z^k)=0
    calc
      _ = (∑ z∈V,((s a b).count z:K)*z^k)-
        (∑ i:Fin 4,∑ j:Fin 4,lagWeight i a*lagWeight j b*
          (∑ z∈V,((s (i.val:K) (j.val:K)).count z:K)*z^k)) := by
        simp only [c,sub_mul,Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = ((s a b).map (fun z=>z^k)).sum-
        (∑ i:Fin 4,∑ j:Fin 4,lagWeight i a*lagWeight j b*
          ((s (i.val:K) (j.val:K)).map (fun z=>z^k)).sum) := by
        rw [←hsum k hk]
        simp_rw [←hsumg _ _ k hk]
      _ = 0 := by
        simp_rw [←ht]
        rw [evalBi_interpolate (p k) (hdeg k (by dsimp [k]; omega)) a b,sub_self]
  have hz := distinct_shifted_moments_zero V (fun z:K=>z)
    (fun _ _ _ _ he=>he) hV c 2 (fun n _=>hm n)
  have hxV : x∈V := Finset.mem_erase.mpr
    ⟨hx0,Finset.mem_union_right S (Multiset.mem_toFinset.mpr hx)⟩
  have hcx := hz x hxV
  have hzg (i j : Fin 4) : (s (i.val:K) (j.val:K)).count x=0 :=
    Multiset.count_eq_zero_of_notMem (fun h=>hnot (hg i j (Multiset.mem_toFinset.mpr h)))
  have hpositive : 0<(s a b).count x := by simpa using (Multiset.count_pos.mpr hx)
  simp only [c,hzg,Nat.cast_zero,mul_zero,Finset.sum_const_zero,sub_zero] at hcx
  exact (Nat.cast_ne_zero.mpr (by omega : (s a b).count x≠0)) hcx

def sumset (S : Finset K) : ℕ→Finset K
  | 0=>{0}
  | n+1=>(S.product (sumset S n)).image (fun t=>t.1+t.2)

theorem multiset_sum_mem_sumset (S : Finset K) (s : Multiset K)
    (hs : ∀ x∈s,x∈S) : s.sum∈sumset S s.card := by
  classical
  induction s using Multiset.induction_on with
  | zero => simp [sumset]
  | @cons a s ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,sumset]
    apply Finset.mem_image.mpr
    refine ⟨(a,s.sum),Finset.mem_product.mpr ⟨hs a (by simp),ih ?_⟩,rfl⟩
    intro x hx
    exact hs x (by simp [hx])

/-- A polynomial on an infinite field with finite image is constant.
No topology, dimension, or spectral classification is used. -/
theorem biPoly_const_of_finite_image (p : BiPoly K) (S : Finset K)
    (hS : ∀ a b,evalBi p a b∈S) : ∃ c : K,p=C c := by
  classical
  let q : BiPoly K := ∏ c ∈ S, (p-C c)
  have hq : q=0 := by
    letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
    apply MvPolynomial.funext
    intro x
    let a:=x 0
    let b:=x 1
    have hx : x=gridPoint a b := by
      funext i
      fin_cases i <;> simp [gridPoint,a,b]
    rw [hx]
    simp only [q,map_prod,map_sub,eval_C,map_zero]
    have hm : evalBi p a b∈S := hS a b
    exact Finset.prod_eq_zero hm (by change evalBi p a b-evalBi p a b=0; simp)
  change (∏ c ∈ S, (p-C c)) = 0 at hq
  obtain ⟨c,hc,hzero⟩ := Finset.prod_eq_zero_iff.mp hq
  exact ⟨c,sub_eq_zero.mp hzero⟩

theorem constant_trace_polynomials
    (p : ℕ→BiPoly K) (s : K→K→Multiset K) (d : ℕ)
    (hdeg : ∀ n≥2,(p n).totalDegree≤3)
    (ht : ∀ a b n,evalBi (p n) a b=((s a b).map (fun x=>x^n)).sum)
    (hc : ∀ a b,(s a b).card=d) : ∀ n,∃ c : K,p n=C c := by
  classical
  obtain ⟨S,hS⟩ := spectral_support_finite p s hdeg ht
  intro n
  let T := S.image (fun x=>x^n)
  apply biPoly_const_of_finite_image (p n) (sumset T d)
  intro a b
  rw [ht]
  have hmem : ∀ x∈(s a b).map (fun y=>y^n),x∈T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨y,hS a b y hy,rfl⟩
  have hsum := multiset_sum_mem_sumset T ((s a b).map (fun x=>x^n)) hmem
  simpa [hc a b] using hsum

-- #print axioms evalBi_interpolate
-- #print axioms spectral_support_finite
-- #print axioms constant_trace_polynomials
end
end RankFiveHalfRoot
