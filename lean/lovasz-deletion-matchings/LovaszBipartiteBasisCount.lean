import LovaszBipartiteTreeCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LovaszBipartiteBasisCount
open Classical LovaszBipartiteTreeCount
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Every unmarked active A-vertex of a basis is high:
    the inverse subdivision and isolated-pair arguments give this
    hypothesis in the original graph proof. -/
theorem card_le_marked_add_high (S X : Finset V) (r : V) (d : V→ℕ)
    (hc : ∀ v∈S, v∉X → v∈highSet S r d) :
    S.card≤X.card+(highSet S r d).card := by
  classical
  have hs : S⊆X ∪ highSet S r d := by
    intro v hv
    by_cases hvX : v∈X
    · exact Finset.mem_union.mpr (Or.inl hvX)
    · exact Finset.mem_union.mpr (Or.inr (hc v hv hvX))
  exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)

theorem odd_basis_order_bound (S X : Finset V) (r : V) (d : V→ℕ)
    (hc : ∀ v∈S, v∉X → v∈highSet S r d)
    (hh : (highSet S r d).card≤X.card-2) :
    2*S.card-1≤if X.card=1 then 1 else 4*X.card-5 := by
  have hs := card_le_marked_add_high S X r d hc
  by_cases hx1 : X.card=1
  · simp [hx1]
    omega
  · simp [hx1]
    omega

/-- At the sharp order every high vertex is unmarked, every
    unmarked vertex high, and their number is exactly d-2. -/
theorem maximal_partition (S X : Finset V) (r : V) (d : V→ℕ)
    (hXS : X⊆S)
    (hc : ∀ v∈S, v∉X → v∈highSet S r d)
    (hh : (highSet S r d).card≤X.card-2)
    (hd : 2≤X.card) (hmax : S.card=2*X.card-2) :
    (highSet S r d).card=X.card-2 ∧
    X ∪ highSet S r d=S ∧ Disjoint X (highSet S r d) := by
  classical
  have huv : X ∪ highSet S r d=S := by
    apply Finset.Subset.antisymm
    · exact Finset.union_subset hXS (Finset.filter_subset _ _)
    · intro v hv
      by_cases hvX : v∈X
      · exact Finset.mem_union.mpr (Or.inl hvX)
      · exact Finset.mem_union.mpr (Or.inr (hc v hv hvX))
  have hbound := card_le_marked_add_high S X r d hc
  have hn : (highSet S r d).card=X.card-2 := by omega
  have heq : (X ∪ highSet S r d).card=X.card+(highSet S r d).card := by
    rw [huv]
    omega
  exact ⟨hn,huv,Finset.card_union_eq_card_add_card.mp heq⟩

/-- A simple nonnegative sum equality: every pointwise lower bound is
    saturated. Reuse native finite sum erasure, no tree assumptions. -/
theorem nat_sum_eq_pointwise (S : Finset V) (f g : V→ℕ)
    (hle : ∀ v∈S,f v≤g v)
    (heq : (∑ v∈S,f v)=(∑ v∈S,g v)) :
    ∀ v∈S,f v=g v := by
  classical
  intro v hv
  have hk : (∑ x∈S.erase v,f x)≤∑ x∈S.erase v,g x :=
    Finset.sum_le_sum (fun x hx=>hle x (Finset.mem_erase.mp hx).2)
  have ef := Finset.sum_erase_add S f hv
  have eg := Finset.sum_erase_add S g hv
  have h := hle v hv
  omega

/-- At maximum order the old root has one child, each unmarked
    vertex exactly two children, and every other marked vertex none.
    In the undirected compressed tree this means marked leaves and
    unmarked trivalent vertices, independent of the root choice. -/
theorem maximal_outdegrees (S X : Finset V) (r : V) (d : V→ℕ)
    (hXS : X⊆S) (hrX : r∈X) (hrpos : 0<d r)
    (hc : ∀ v∈S, v∉X → v∈highSet S r d)
    (hh : (highSet S r d).card≤X.card-2)
    (hd : 2≤X.card) (hmax : S.card=2*X.card-2)
    (hsum : (∑ v∈S,d v)=S.card-1) :
    d r=1 ∧ (∀ v∈X,v≠r → d v=0) ∧ (∀ v∈S,v∉X → d v=2) := by
  classical
  obtain ⟨hHcard,hunion,hdis⟩ := maximal_partition S X r d hXS hc hh hd hmax
  let H := highSet S r d
  have hrS : r∈S := hXS hrX
  have hrH : r∉H := by
    intro hrh
    exact Finset.disjoint_left.mp hdis hrX hrh
  let f (v:V) := (if v=r then (1:ℕ) else 0)+(if v∈H then 2 else 0)
  have hf : ∀ v∈S, f v≤d v := by
    intro v hv
    by_cases hvr : v=r
    · subst v
      simp [f,hrH]
      omega
    · by_cases hvH : v∈H
      · have hvh : High r d v := (Finset.mem_filter.mp hvH).2
        have h2 : 2≤d v := by simpa [High,hvr] using hvh
        simp [f,hvr,hvH,h2]
      · simp [f,hvr,hvH]
  have hsumr : (∑ v∈S,if v=r then (1:ℕ) else 0)=1 := by
    rw [Finset.sum_eq_single_of_mem r hrS]
    · simp
    · intro v hv hvn
      simp [hvn]
  have hfil : S.filter (fun v=>v∈H)=H := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hv
      exact ⟨(Finset.mem_filter.mp hv).1,hv⟩
  have hsumH : (∑ v∈S,if v∈H then (2:ℕ) else 0)=2*H.card := by
    calc
      _ = ∑ v∈S.filter (fun v=>v∈H),(2:ℕ) :=
        (Finset.sum_filter (fun v=>v∈H) (fun _=>(2:ℕ))).symm
      _ = _ := by rw [hfil]; simp [Nat.mul_comm]
  have hfsum : (∑ v∈S,f v)=(∑ v∈S,d v) := by
    simp only [f,Finset.sum_add_distrib,hsumr,hsumH,hsum]
    change 1+2*(highSet S r d).card=S.card-1
    omega
  have hpt := nat_sum_eq_pointwise S f d hf hfsum
  refine ⟨?_,?_,?_⟩
  · simpa [f,hrH] using (hpt r hrS).symm
  · intro v hv hvr
    have hvH : v∉H := fun ht=>Finset.disjoint_left.mp hdis hv ht
    simpa [f,hvr,hvH] using (hpt v (hXS hv)).symm
  · intro v hv hvX
    have hvH : v∈H := hc v hv hvX
    have hvr : v≠r := fun he=>hvX (he.symm ▸ hrX)
    simpa [f,hvr,hvH] using (hpt v hv).symm

#print axioms card_le_marked_add_high
#print axioms odd_basis_order_bound
#print axioms maximal_partition
#print axioms nat_sum_eq_pointwise
#print axioms maximal_outdegrees
end
end LovaszBipartiteBasisCount

