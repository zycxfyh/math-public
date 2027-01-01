import FCWOW40Ambient

namespace FCWOW40Ambient
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40LocalShore FCWOW40BridgeGain
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Conditional bridge-block bound in the original Nat quantities, not
    a bound for arbitrary graphs without the stated maximum-witness data.
    The bridge guard lives in H=G[S], not G itself. -/
theorem original_bridge_gain (G : SimpleGraph V) (S : Finset V)
    (hS : MaxBipWitness G S)
    (label : ↥(S : Set V) → ι)
    (A B : ι → Finset ↥(S : Set V)) (k : ι → Nat)
    (hcover : (univ : Finset ι).biUnion (fun i => A i ∪ B i) =
      (univ : Finset ↥(S : Set V)))
    (hlabel : ∀ i z, z ∈ A i ∪ B i → label z = i)
    (hAB : ∀ i, Disjoint (A i) (B i))
    (hA : ∀ i, IndependentOn (G.induce (S : Set V)) (A i))
    (hB : ∀ i, IndependentOn (G.induce (S : Set V)) (B i))
    (hsize : ∀ i, (A i).card ≤ (B i).card)
    (hguard : ∀ i, CycleGuardOn (G.induce (S : Set V)) (A i ∪ B i) (k i))
    (hcross : ∀ a b, s(a,b) ∈ (G.induce (S : Set V)).edgeSet →
      label a ≠ label b → (G.induce (S : Set V)).IsBridge s(a,b)) :
    bipSize G + (∑ i, gain (A i).card (B i).card (k i)) ≤ 2*forestSize G ∧
    bipSize G + (∑ i, min ((A i).card+(B i).card) (2*k i)) ≤ 2*forestSize G ∧
    (pathCoverNumber G+1 ≤ (∑ i, gain (A i).card (B i).card (k i)) →
      pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G) := by
  obtain ⟨R,_,hR,_,he,hc⟩ :=
    exists_retained_forest (G.induce (S : Set V)) label A B k hlabel hAB hA hB hsize hguard hcross
  have hu : ((univ : Finset ι).biUnion (fun i => A i ∪ B i)).card = bipSize G := by
    rw [hcover,Finset.card_univ]
    exact (Fintype.card_of_finset' (p := (S : Set V)) S (fun _ => Iff.rfl)).trans hS.2
  have hf := induced_forest_card_lower G S R hR
  change ((univ : Finset ι).biUnion (fun i => A i ∪ B i)).card +
    (∑ i, gain (A i).card (B i).card (k i)) = 2*R.card at he
  change ((univ : Finset ι).biUnion (fun i => A i ∪ B i)).card +
    (∑ i, min ((A i).card+(B i).card) (2*k i)) ≤ 2*R.card at hc
  rw [hu] at he hc
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intro hp
    omega

end FCWOW40Ambient
