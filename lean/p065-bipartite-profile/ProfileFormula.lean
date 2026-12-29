import ProfileNormalize
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
namespace SparsePartition

/-- A candidate is either pure, or r full bins, one exceptional low
    quota z, and t balanced low quotas. The count e with value d+1
    is strictly smaller than t unless t=0. -/
def lowCandidate (k m a : ℕ) (c : ℤ) : Prop :=
  (a=k*m ∧ c=0) ∨
  ∃ r z d e : ℕ,
    r<k ∧ r=a/m ∧ 2*z≤m ∧ 2*d≤m ∧
    (e>0 → 2*(d+1)≤m) ∧
    (let t := k-r-1
     (t=0 → d=0 ∧ e=0) ∧ (t>0 → e<t) ∧
     a=r*m+z+t*d+e ∧ z+t*d+e<m ∧
     c=f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1))

def candidate (k m a : ℕ) (c : ℤ) : Prop :=
  lowCandidate k m a c ∨ lowCandidate k m (k*m-a) c

lemma sum_constant_on {I : Type*} (S : Finset I) (x : I→ℕ) (m : ℕ)
    (h : ∀ i∈S, x i=m) : ∑ i∈S, x i=S.card*m := by
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul]; rfl

lemma low_mass {k m a : ℕ} {x : Fin k→ℕ}
    (hx : feasible m a x) :
    a = (k-(lowSet m x).card)*m + ∑ i∈lowSet m x, x i := by
  classical
  let S := lowSet m x
  let U := (Finset.univ : Finset (Fin k)) \ S
  have hu : ∀ i∈U, x i=m := by
    intro i hi
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 (mem_lowSet.mpr h)
  have he := Finset.sum_sdiff (f:=x) (Finset.subset_univ S)
  change (∑ i∈U,x i)+(∑ i∈S,x i)=∑ i,x i at he
  have hc : U.card=k-S.card := by simp [U,Finset.card_sdiff_of_subset,Finset.subset_univ]
  rw [sum_constant_on U x m hu, hc, hx.2] at he
  exact he.symm

lemma low_score {k m : ℕ} (x : Fin k→ℕ) :
    score m x = ∑ i∈lowSet m x, f m (x i) := by
  classical
  let S := lowSet m x
  let U := (Finset.univ : Finset (Fin k)) \ S
  have hu : ∀ i∈U, x i=m := by
    intro i hi
    by_contra h
    exact (Finset.mem_sdiff.mp hi).2 (mem_lowSet.mpr h)
  have he := Finset.sum_sdiff (f:=fun i => f m (x i)) (Finset.subset_univ S)
  change (∑ i∈U,f m (x i))+(∑ i∈S,f m (x i))=score m x at he
  have hz : ∑ i∈U,f m (x i)=0 := Finset.sum_eq_zero (fun i hi => by rw [hu i hi, f_full])
  rw [hz,zero_add] at he
  exact he.symm

lemma div_exact {a r m b : ℕ} (hm : m>0) (hb : b<m) (h : a=r*m+b) :
    a/m=r := by
  rw [h, Nat.mul_comm r m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, add_zero]

/-- Expose the single-exception shape of any lexically optimal low orientation. -/
theorem low_candidate_of_optimal {k m a : ℕ} {x : Fin k→ℕ}
    (hm : m>0) (hx : optimal m a x) (hl : lowForm m x) :
    lowCandidate k m a (score m x) := by
  classical
  let S := lowSet m x
  let r := k-S.card
  have hmass := low_mass hx.1
  have hscore := low_score (m:=m) x
  change a=r*m+∑ i∈S,x i at hmass
  change score m x=∑ i∈S,f m (x i) at hscore
  have hb : (∑ i∈S,x i)<m := residual_small hm hx hl
  have hdiv : a/m=r := div_exact hm hb hmass
  by_cases hS : S.Nonempty
  · right
    have hspos := Finset.card_pos.mpr hS
    have hsk : S.card≤k := by simpa using Finset.card_le_univ S
    have hr : r<k := by dsimp [r]; omega
    have hpick : ∃ j∈S, ∀ i∈S, i≠j → ¬central m (x i) := by
      by_cases hc : ∃ j∈S, central m (x j)
      · obtain ⟨j,hj,hcj⟩ := hc
        exact ⟨j,hj,fun i hi hne hci => hne (low_central_unique hx hl hi hj hci hcj)⟩
      · obtain ⟨j,hj⟩ := hS
        exact ⟨j,hj,fun i hi _ hci => hc ⟨i,hi,hci⟩⟩
    obtain ⟨j,hj,hrest⟩ := hpick
    let R := S.erase j
    let t := k-r-1
    have ht : R.card=t := by
      dsimp [R,t,r]
      rw [Finset.card_erase_of_mem hj]
      omega
    have hzlow : 2*x j≤m := (hl j).resolve_left (mem_lowSet.mp hj)
    have hsum := Finset.sum_erase_add S x hj
    change (∑ i∈R,x i)+x j=∑ i∈S,x i at hsum
    have hsumf := Finset.sum_erase_add S (fun i => f m (x i)) hj
    change (∑ i∈R,f m (x i))+f m (x j)=∑ i∈S,f m (x i) at hsumf
    by_cases hR : R.Nonempty
    · obtain ⟨l,hlR,hmin⟩ := Finset.exists_min_image R x hR
      let d := x l
      let E := R.filter (fun i => x i=d+1)
      let e := E.card
      let F := R.filter (fun i => x i≠d+1)
      have hdc : ∀ i∈R, x i=d ∨ x i=d+1 := by
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hl' := Finset.mem_erase.mp hlR
        have hp := low_tail_close hx hl hl'.2 hi'.2 (hrest l hl'.2 hl'.1) (hrest i hi'.2 hi'.1)
        have hm' := hmin i hi
        change d≤x i at hm'
        change x i≤d+1 at hp
        omega
      have hd : 2*d≤m := (hl l).resolve_left (mem_lowSet.mp (Finset.mem_erase.mp hlR).2)
      have he' : e>0 → 2*(d+1)≤m := by
        intro he
        obtain ⟨i,hi⟩ := Finset.card_pos.mp he
        have hip := Finset.mem_filter.mp hi
        have hli := (hl i).resolve_left (mem_lowSet.mp (Finset.mem_erase.mp hip.1).2)
        omega
      have he_lt : e<t := by
        have he_sub : E⊆R := Finset.filter_subset _ _
        have hne : l∉E := by simp [E,d]
        have hss : E⊂R := Finset.ssubset_iff_subset_ne.mpr ⟨he_sub,fun heq=>hne (heq.symm ▸ hlR)⟩
        have hec := Finset.card_lt_card hss
        omega
      have hF : F.card=t-e := by
        have hec := Finset.card_filter_add_card_filter_not (s:=R) (p:=fun i => x i=d+1)
        change e+F.card=R.card at hec
        omega
      have hEvalues : ∀ i∈E, x i=d+1 := fun i hi => (Finset.mem_filter.mp hi).2
      have hFvalues : ∀ i∈F, x i=d := by
        intro i hi
        have h := Finset.mem_filter.mp hi
        exact (hdc i h.1).resolve_right h.2
      have hRsum : (∑ i∈R,x i)=t*d+e := by
        have hec := Finset.sum_filter_add_sum_filter_not R (fun i => x i=d+1) x
        change (∑ i∈E,x i)+(∑ i∈F,x i)=∑ i∈R,x i at hec
        rw [sum_constant_on E x (d+1) hEvalues, sum_constant_on F x d hFvalues,hF] at hec
        change e*(d+1)+(t-e)*d=∑ i∈R,x i at hec
        have he_le : e≤t := he_lt.le
        have heq : e*(d+1)+(t-e)*d=t*d+e := by
          rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.add_right_comm]
          have : e*d≤t*d := Nat.mul_le_mul_right _ he_le
          omega
        omega
      have hRscore : (∑ i∈R,f m (x i))=(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1) := by
        have hec := Finset.sum_filter_add_sum_filter_not R (fun i => x i=d+1) (fun i=>f m (x i))
        change (∑ i∈E,f m (x i))+(∑ i∈F,f m (x i))=∑ i∈R,f m (x i) at hec
        have he₁ : (∑ i∈E,f m (x i))=(e:ℤ)*f m (↑d+1) := by
          rw [Finset.sum_congr rfl (fun i hi=>congrArg (fun v : ℕ => f m v) (hEvalues i hi))]
          simp [e]
        have he₂ : (∑ i∈F,f m (x i))=(t-e:ℕ)*f m d := by
          rw [Finset.sum_congr rfl (fun i hi=>congrArg (fun v : ℕ => f m v) (hFvalues i hi))]
          simp [hF]
        rw [he₁,he₂] at hec
        omega
      refine ⟨r,x j,d,e,hr,hdiv.symm,hzlow,hd,he',?_⟩
      change (t=0 → d=0 ∧ e=0) ∧ (t>0 → e<t) ∧
        a=r*m+x j+t*d+e ∧ x j+t*d+e<m ∧
        score m x=f m (x j)+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1)
      rw [hRsum] at hsum
      rw [hRscore] at hsumf
      refine ⟨fun h=>False.elim (by omega),fun _=>he_lt,?_,?_,?_⟩ <;> omega
    · have hEmpty : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      have ht0 : t=0 := by rw [hEmpty] at ht; simpa using ht.symm
      rw [hEmpty] at hsum hsumf
      simp only [Finset.sum_empty,zero_add] at hsum hsumf
      refine ⟨r,x j,0,0,hr,hdiv.symm,hzlow,by omega,by omega,?_⟩
      change (t=0 → (0:ℕ)=0 ∧ (0:ℕ)=0) ∧ (t>0 → 0<t) ∧
        a=r*m+x j+t*0+0 ∧ x j+t*0+0<m ∧
        score m x=f m (x j)+(t-0:ℕ)*f m 0+(0:ℤ)*f m (0+1)
      simp [ht0,hmass,← hsum, hscore,←hsumf]
      omega
  · left
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [he] at hmass hscore
    simp only [Finset.sum_empty,add_zero] at hmass hscore
    have hr : r=k := by simp [r,he]
    exact ⟨by simpa [hr] using hmass,hscore⟩

theorem candidate_of_optimal {k m a : ℕ} {x : Fin k→ℕ}
    (hm : m>0) (hx : optimal m a x) : candidate k m a (score m x) := by
  rcases low_or_complement hx with hl|hh
  · exact Or.inl (low_candidate_of_optimal hm hx hl)
  · have h := low_candidate_of_optimal hm (complement_optimal hx) hh
    rw [complement_score hx.1.1, Fintype.card_fin] at h
    exact Or.inr h

end SparsePartition
