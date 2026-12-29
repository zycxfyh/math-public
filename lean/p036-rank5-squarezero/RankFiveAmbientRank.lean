import RankFiveRelationBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Lean.Elab.Tactic.Omega

namespace RankFiveAmbientRank
open RankFiveRelationBridge
open scoped BigOperators
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Native K-bilinear multiplication. No associative multiplication
structure or power monoid is used. A commutative baric algebra additionally
requires m x y=m y x and a multiplicative nonzero linear weight. -/
abbrev Mul (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  V→ₗ[K] V→ₗ[K] V

/-- pp x i = x^(i+1), with the original recursively left-multiplied
principal powers. In the commutative case this is the original convention. -/
def pp (m : Mul K V) (x : V) : ℕ→V
  | 0 => x
  | i+1 => m x (pp m x i)

@[simp] theorem pp_zero (m : Mul K V) (x : V) : pp m x 0=x := rfl
theorem pp_succ (m : Mul K V) (x : V) (i : ℕ) : pp m x (i+1)=m x (pp m x i) := rfl

def Baric (m : Mul K V) (ω : V→ₗ[K] K) : Prop :=
  ∀x y,ω (m x y)=ω x*ω y

/-- Literal degree r+1 monic homogeneous principal train identity
x^(r+1)+Σ_{i<r} c_i ω(x)^(r-i) x^(i+1)=0.
Existence at r≤4 is exactly rank at most five, not a fixed power law. -/
def TrainAt (m : Mul K V) (ω : V→ₗ[K] K) (r : ℕ) : Prop :=
  ∃c : ℕ→K,∀x : V,pp m x r+
    (∑ i∈Finset.range r,(c i*(ω x)^(r-i)) • pp m x i)=0

def RankAtMostFive (m : Mul K V) (ω : V→ₗ[K] K) : Prop :=
  ∃r≤4,TrainAt m ω r

/-- Multiply the identity by x on the left. The padded coefficient at
degree one is zero; all other coefficients keep exactly their values. -/
theorem train_succ (m : Mul K V) (ω : V→ₗ[K] K) {r : ℕ}
    (h : TrainAt m ω r) : TrainAt m ω (r+1) := by
  obtain ⟨c,hc⟩:=h
  let c' : ℕ→K := fun i=>if i=0 then 0 else c (i-1)
  refine ⟨c',?_⟩
  intro x
  have hh:=congrArg (m x) (hc x)
  simp only [map_add,map_sum,map_smul,map_zero,←pp_succ] at hh
  rw [Finset.sum_range_succ']
  simpa [c',Nat.succ_sub_succ_eq_sub] using hh

theorem rank_pad (m : Mul K V) (ω : V→ₗ[K] K)
    (h : RankAtMostFive m ω) : TrainAt m ω 4 := by
  obtain ⟨r,hr,ht⟩:=h
  have hr' : ∃n,4=r+n := Nat.exists_eq_add_of_le hr
  obtain ⟨n,h⟩:=hr'
  rw [h]
  clear h
  induction n with
  | zero => simpa using ht
  | succ n ih => exact train_succ m ω ih

theorem pp_weight (m : Mul K V) (ω : V→ₗ[K] K) (h : Baric m ω) (x : V) (i : ℕ) :
    ω (pp m x i)=(ω x)^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pp_succ,h,ih,pow_succ (ω x) (i+1)]
    exact mul_comm _ _

/-- The prescribed degree-five relation at weight zero forces the fifth
principal power to be zero, regardless of lower coefficients. -/
theorem fifth_zero (m : Mul K V) (ω : V→ₗ[K] K)
    (h : TrainAt m ω 4) {x : V} (hx : ω x=0) : pp m x 4=0 := by
  obtain ⟨c,hc⟩:=h
  have hh:=hc x
  have hs : (∑ i∈Finset.range 4,(c i*(ω x)^(4-i)) • pp m x i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i<4:=Finset.mem_range.mp hi
    have hsub : 4-i≠0 := by omega
    simp [hx,zero_pow hsub]
  rw [hs,add_zero] at hh
  exact hh

def DifferencesFive (m : Mul K V) (ω : V→ₗ[K] K) (q2 q1 q0 : K) : Prop :=
  ∀x : V,ω x=1 →
    (pp m x 4-pp m x 3)+q2 • (pp m x 3-pp m x 2)+
      q1 • (pp m x 2-pp m x 1)+q0 • (pp m x 1-pp m x 0)=0

/-- The same monic cubic acts on all weight-one consecutive differences.
The coefficient of x is determined by evaluating weight at a weight-one
generator. We retain the universal coefficient tuple; it does not vary
with x. -/
theorem difference_relation (m : Mul K V) (ω : V→ₗ[K] K)
    (hb : Baric m ω) (e : V) (he : ω e=1) (h : TrainAt m ω 4) :
    ∃q2 q1 q0 : K,DifferencesFive m ω q2 q1 q0 := by
  obtain ⟨c,hc⟩:=h
  have hh:=congrArg ω (hc e)
  have hsum : (1:K)+c 0+c 1+c 2+c 3=0 := by
    simpa [pp_weight m ω hb,he,Finset.sum_range_succ,add_assoc] using hh
  have h0 : c 0=-(1+c 3+c 2+c 1) := by linear_combination hsum
  refine ⟨1+c 3,1+c 3+c 2,1+c 3+c 2+c 1,?_⟩
  intro x hx
  have ht:=hc x
  have hv : pp m x 4+c 3 • pp m x 3+c 2 • pp m x 2+
      c 1 • pp m x 1+c 0 • pp m x 0=0 := by
    calc
      _ = pp m x 4+(∑ i∈Finset.range 4,(c i*(ω x)^(4-i)) • pp m x i) := by
        norm_num [Finset.sum_range_succ,hx]
        abel
      _=0 := ht
  rw [difference_form (pp m x 0) (pp m x 1) (pp m x 2)
    (pp m x 3) (pp m x 4) (c 3) (c 2) (c 1)]
  rw [h0] at hv
  simpa only [sub_eq_add_neg,neg_smul] using hv

theorem difference_step (m : Mul K V) (x : V) (i : ℕ) :
    m x (pp m x (i+1)-pp m x i)=pp m x (i+2)-pp m x (i+1) := by
  rw [map_sub]
  rfl

#print axioms train_succ
#print axioms rank_pad
#print axioms pp_weight
#print axioms fifth_zero
#print axioms difference_relation
#print axioms difference_step
end RankFiveAmbientRank
