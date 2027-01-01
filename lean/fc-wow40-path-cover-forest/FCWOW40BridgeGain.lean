/- Quantitative continuation of the accepted native bridge-fibre criterion.
   This theorem uses supplied cells in a graph H (typically the actual
   induced bipartite witness), not the full WOWII conjecture. -/
import FCWOW40LocalShore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FCWOW40BridgeGain
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40LocalShore
open scoped BigOperators

def gain (a b k : Nat) : Nat := b-a+2*min a k

theorem gain_exact {a b k : Nat} (hab : a ≤ b) :
    a+b+gain a b k = 2*(b+min a k) := by
  unfold gain
  omega

theorem gain_coarse {a b k : Nat} (hab : a ≤ b) :
    min (a+b) (2*k) ≤ gain a b k := by
  unfold gain
  by_cases hk : a ≤ k
  · rw [Nat.min_eq_left hk]
    have hm := Nat.min_le_left (a+b) (2*k)
    omega
  · rw [Nat.min_eq_right (show k ≤ a by omega)]
    have hm := Nat.min_le_right (a+b) (2*k)
    omega

variable {V ι : Type*} [DecidableEq V] [Fintype ι]

/-- Cell membership entails its actual label. This is enough to count
    every retained point once, even with empty cells. -/
theorem labeled_card (label : V → ι) (C : ι → Finset V)
    (hl : ∀ i z, z ∈ C i → label z = i) :
    ((univ : Finset ι).biUnion C).card = ∑ i, (C i).card := by
  classical
  apply Finset.card_biUnion
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr fun z hzi hzj =>
    hij ((hl i z hzi).symm.trans (hl j z hzj))

theorem selected_fiber_eq (label : V → ι) (C : ι → Finset V)
    (hl : ∀ i z, z ∈ C i → label z = i) (i : ι) :
    {z : V | z ∈ ((univ : Finset ι).biUnion C : Set V) ∧ label z = i} =
      (C i : Set V) := by
  ext z
  change (z ∈ (univ : Finset ι).biUnion C ∧ label z = i) ↔ z ∈ C i
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h.1
    have he : j = i := (hl j z hj).symm.trans h.2
    simpa only [he] using hj
  · intro hz
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hz⟩,hl i z hz⟩

/-- Exact constructive finite forest gain for a supplied graph and its
    labeled two-shore cells. Cross-label edges need not be absent; they
    must be bridges of this very input graph. Cycles outside each cell
    need not meet its lower-length guard. -/
theorem exists_retained_forest (G : SimpleGraph V) (label : V → ι)
    (A B : ι → Finset V) (k : ι → Nat)
    (hlabel : ∀ i z, z ∈ A i ∪ B i → label z = i)
    (hAB : ∀ i, Disjoint (A i) (B i))
    (hA : ∀ i, IndependentOn G (A i))
    (hB : ∀ i, IndependentOn G (B i))
    (hsize : ∀ i, (A i).card ≤ (B i).card)
    (hguard : ∀ i, CycleGuardOn G (A i ∪ B i) (k i))
    (hcross : ∀ a b, s(a,b) ∈ G.edgeSet →
      label a ≠ label b → G.IsBridge s(a,b)) :
    let U := (univ : Finset ι).biUnion (fun i => A i ∪ B i)
    ∃ R : Finset V, R ⊆ U ∧ AcyclicLiteral (G.induce (R : Set V)) ∧
      R.card = (∑ i, ((B i).card+min (A i).card (k i))) ∧
      U.card + (∑ i, gain (A i).card (B i).card (k i)) = 2*R.card ∧
      U.card + (∑ i, min ((A i).card+(B i).card) (2*k i)) ≤ 2*R.card := by
  classical
  let U := (univ : Finset ι).biUnion (fun i => A i ∪ B i)
  have hx : ∀ i, ∃ T ⊆ A i, (T : Finset V).card = min (A i).card (k i) :=
    fun i => Finset.exists_subset_card_eq (Nat.min_le_left _ _)
  let T : ι → Finset V := fun i => Classical.choose (hx i)
  have hTA : ∀ i, T i ⊆ A i := fun i => (Classical.choose_spec (hx i)).1
  have hTc : ∀ i, (T i).card = min (A i).card (k i) :=
    fun i => (Classical.choose_spec (hx i)).2
  let C : ι → Finset V := fun i => T i ∪ B i
  let R := (univ : Finset ι).biUnion C
  have hsub : ∀ i, C i ⊆ A i ∪ B i := by
    intro i z hz
    exact mem_union.mpr ((mem_union.mp hz).imp (fun h => hTA i h) id)
  have hCL : ∀ i z, z ∈ C i → label z = i :=
    fun i z hz => hlabel i z (hsub i hz)
  have hR : R ⊆ U := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨i,hi,hsub i hzi⟩
  have hacyc : AcyclicLiteral (G.induce (R : Set V)) := by
    apply (induced_acyclic_iff_bridge_fibers label (R : Set V) hcross).mpr
    intro i
    change AcyclicLiteral (G.induce {z : V | z ∈ ((univ : Finset ι).biUnion C : Set V) ∧ label z = i})
    rw [selected_fiber_eq label C hCL i]
    exact small_shore_acyclic (A i) (B i) (T i) (hguard i) (hTA i)
      (hA i) (hB i) (by rw [hTc i]; exact Nat.min_le_right _ _)
  have hu : U.card = ∑ i, ((A i).card+(B i).card) := by
    change ((univ : Finset ι).biUnion (fun i => A i ∪ B i)).card = _
    rw [labeled_card label (fun i => A i ∪ B i) hlabel]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_union_of_disjoint (hAB i)
  have hr : R.card = ∑ i, ((B i).card+min (A i).card (k i)) := by
    change ((univ : Finset ι).biUnion C).card = _
    rw [labeled_card label C hCL]
    apply Finset.sum_congr rfl
    intro i _
    change (T i ∪ B i).card = _
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left (hTA i) (hAB i)),
      hTc i, Nat.add_comm]
  have he : U.card + (∑ i, gain (A i).card (B i).card (k i)) = 2*R.card := by
    calc
      _ = ∑ i, ((A i).card+(B i).card+gain (A i).card (B i).card (k i)) := by
        rw [Finset.sum_add_distrib, hu]
      _ = ∑ i, (2*((B i).card+min (A i).card (k i))) := by
        exact Finset.sum_congr rfl fun i _ => gain_exact (hsize i)
      _ = 2*R.card := by
        simp only [two_mul, Finset.sum_add_distrib, ← hr]
  have hc : (∑ i, min ((A i).card+(B i).card) (2*k i)) ≤
      ∑ i, gain (A i).card (B i).card (k i) :=
    Finset.sum_le_sum fun i _ => gain_coarse (hsize i)
  exact ⟨R,hR,hacyc,hr,he,(Nat.add_le_add_left hc U.card).trans he.le⟩

end FCWOW40BridgeGain
