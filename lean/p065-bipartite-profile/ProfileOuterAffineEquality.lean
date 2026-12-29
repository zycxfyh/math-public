import ProfileGeneralKGrid
import ProfileAllOrdinaryRows
open scoped BigOperators
open SimpleGraph

namespace SparsePartition.RealPower
noncomputable section

/-- Precisely the rounded-balanced shape, before any labels are forgotten. -/
def outerRoundedShape {k : ℕ} (a : ℕ) (x : Fin k→ℕ) : Prop :=
  ∀ i, x i=a/k ∨ x i=a/k+1

def outerSingletonShape {k : ℕ} (a : ℕ) (x : Fin k→ℕ) : Prop :=
  ∃ j, x j=a ∧ ∀ i≠j, x i=0

/-- New equality extraction for finite affine minorants. At nonzero
remainder the strictness outside the two contacts suffices. At zero
remainder only strictness to the left of the grid contact is needed. -/
theorem outer_rounded_of_affine {k m a : ℕ} {p C S : ℝ} {x : Fin k→ℕ}
    (hk : 0<k) (hx : feasible m a x)
    (hB : generalBalancedScore p m k a=(k:ℝ)*C+S*a)
    (hcost : cost m p x≤generalBalancedScore p m k a)
    (hline : ∀ i, C+S*x i≤F m p (x i))
    (hstrict : ∀ i, ((0<a%k ∧ x i≠a/k ∧ x i≠a/k+1) ∨
      (a%k=0 ∧ x i<a/k)) → C+S*x i<F m p (x i)) :
    outerRoundedShape a x := by
  classical
  have hsum : (∑ i : Fin k,(C+S*(x i:ℝ)))=generalBalancedScore p m k a := by
    rw [hB,Finset.sum_add_distrib,←Finset.mul_sum,←Nat.cast_sum,hx.2]
    simp
  have hno (i : Fin k) : ¬ ((0<a%k ∧ x i≠a/k ∧ x i≠a/k+1) ∨
      (a%k=0 ∧ x i<a/k)) := by
    intro hi
    have h := Finset.sum_lt_sum (fun j _=>hline j)
      ⟨i,Finset.mem_univ i,hstrict i hi⟩
    change (∑ j : Fin k,(C+S*(x j:ℝ)))<cost m p x at h
    rw [hsum] at h
    exact not_lt_of_ge hcost h
  intro i
  by_cases he : a%k=0
  · have hle (j : Fin k) : a/k≤x j := by
      by_contra! h
      exact hno j (Or.inr ⟨he,h⟩)
    left
    apply le_antisymm _ (hle i)
    by_contra! h
    have hsumN : (∑ j : Fin k,a/k)<∑ j,x j :=
      Finset.sum_lt_sum (fun j _=>hle j) ⟨i,Finset.mem_univ i,h⟩
    rw [hx.2] at hsumN
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsumN
    change k*(a/k)<a at hsumN
    have hmass := Nat.mod_add_div a k
    rw [he,zero_add] at hmass
    exact (not_lt_of_ge hmass.ge) hsumN
  · by_contra! h
    exact hno i (Or.inl ⟨Nat.pos_of_ne_zero he,h.1,h.2⟩)

/-- Shape-only cost identity for a rounded vector with genuine total a. -/
lemma outer_rounded_cost {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hk : 0<k) (hx : feasible m a x) (hshape : outerRoundedShape a x) :
    cost m p x=generalBalancedScore p m k a := by
  classical
  let d:=a/k
  let E:=Finset.univ.filter (fun i:Fin k=>x i=d+1)
  let R:=Finset.univ.filter (fun i:Fin k=>x i≠d+1)
  have he (i:Fin k) (hi:i∈E) : x i=d+1 := (Finset.mem_filter.mp hi).2
  have hr (i:Fin k) (hi:i∈R) : x i=d :=
    (hshape i).resolve_right (Finset.mem_filter.mp hi).2
  have hc := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ : Finset (Fin k))) (p:=fun i=>x i=d+1)
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  change E.card+R.card=k at hc
  have hR : R.card=k-E.card := by omega
  have hmass := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i=>x i=d+1) x
  change (∑ i∈E,x i)+(∑ i∈R,x i)=∑ i,x i at hmass
  rw [Finset.sum_congr rfl (fun i hi=>he i hi),
      Finset.sum_congr rfl (fun i hi=>hr i hi),hx.2] at hmass
  simp only [Finset.sum_const,nsmul_eq_mul] at hmass
  change E.card*(d+1)+R.card*d=a at hmass
  have heq : E.card+k*d=a := by
    rw [hR,Nat.mul_add,Nat.mul_one,Nat.sub_mul] at hmass
    have H := Nat.mul_le_mul_right d (show E.card≤k by omega)
    omega
  have hE : E.card=a%k := by
    have H := Nat.mod_add_div a k
    dsimp [d] at heq
    omega
  have hcost := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i=>x i=d+1) (fun i=>F m p (x i))
  change (∑ i∈E,F m p (x i))+(∑ i∈R,F m p (x i))=cost m p x at hcost
  rw [Finset.sum_congr rfl (fun i hi=>congrArg (fun n:ℕ=>F m p n) (he i hi)),
      Finset.sum_congr rfl (fun i hi=>congrArg (fun n:ℕ=>F m p n) (hr i hi))] at hcost
  simp only [Finset.sum_const,nsmul_eq_mul] at hcost
  rw [hR,hE,add_comm] at hcost
  exact hcost.symm

/-- Graph consumer of the fixed-shore all-optimizer statement. The later
explicit cutoff theorem supplies hquota; these are original assignments. -/
theorem outer_graph_all_iff_of_quota {k m a : ℕ} {p : ℝ}
    (hquota : ∀ x : Fin k→ℕ, feasible m a x →
      (costOnlyMinimal m a p x ↔
        (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
        (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)))
    {q : Fin a ⊕ Fin (k*m-a)→Fin k} (hq : balanced m q) :
    (∀ v : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m v →
      graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
        graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) v) ↔
      (outerRoundedShape a (leftCount q) ∧ generalBalancedScore p m k a≤F m p a) ∨
      (outerSingletonShape a (leftCount q) ∧ F m p a≤generalBalancedScore p m k a) := by
  have hqf : feasible m a (leftCount q) := by simpa using (complete_quota q m hq).1
  rw [←hquota _ hqf]
  constructor
  · intro h
    refine ⟨hqf,?_⟩
    intro x hx
    obtain ⟨v,hv,hvc,_⟩ := quota_balanced hx
    simpa only [complete_cost p q m hq,complete_cost p v m hv,hvc] using h v hv
  · intro h v hv
    rw [complete_cost p q m hq,complete_cost p v m hv]
    exact h.2 _ (by simpa using (complete_quota v m hv).1)

#print axioms outer_rounded_of_affine
#print axioms outer_rounded_cost
#print axioms outer_graph_all_iff_of_quota
end
end SparsePartition.RealPower
