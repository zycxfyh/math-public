/- Separate narrow real-ceiling adapter. Admit only if the exact real-floor
   root is physically available; never block the Nat graph result on it. -/
import FCWOW40AmbientAudit
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace FCWOW40Ambient
open SimpleGraph Finset FCWOW40BridgeFiber FCWOW40LocalShore FCWOW40BridgeGain
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

theorem literal_ceil_of_nat (p b f : Nat) (h : p+b+1 ≤ 2*f) :
    ⌈(((p : ℝ)+(b : ℝ)+1)/2)⌉ ≤ (f : ℤ) := by
  rw [Int.ceil_le,Int.cast_natCast]
  apply (div_le_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).mpr
  have hc : ((p+b+1 : Nat) : ℝ) ≤ ((2*f : Nat) : ℝ) := Nat.cast_le.mpr h
  simpa [mul_comm] using hc

theorem original_bridge_ceiling (G : SimpleGraph V) (S : Finset V)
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
      label a ≠ label b → (G.induce (S : Set V)).IsBridge s(a,b)) 
    (hp : pathCoverNumber G+1 ≤ (∑ i, gain (A i).card (B i).card (k i))) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉ ≤ (forestSize G : ℤ) := by
  have h := original_bridge_gain G S hS label A B k hcover hlabel hAB hA hB hsize hguard hcross
  exact literal_ceil_of_nat _ _ _ (h.2.2 hp)

theorem c4_ceiling :
    ⌈(((pathCoverNumber FCWOW40BridgeFiberStandaloneAudit.fixtureC4 : ℝ)+
       (bipSize FCWOW40BridgeFiberStandaloneAudit.fixtureC4 : ℝ)+1)/2)⌉ ≤
       (forestSize FCWOW40BridgeFiberStandaloneAudit.fixtureC4 : ℤ) :=
  literal_ceil_of_nat _ _ _ FCWOW40AmbientAudit.c4_original_nat

end FCWOW40Ambient

#print axioms FCWOW40Ambient.literal_ceil_of_nat
#print axioms FCWOW40Ambient.original_bridge_ceiling
#print axioms FCWOW40Ambient.c4_ceiling
