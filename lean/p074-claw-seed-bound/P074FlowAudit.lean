/- Independent native follow-on controls. UNCOMPILED.
   The graph is the already-qualified 56-vertex cluster control; the new
   proof checks failure of the actual all-boundaries property without
   enumerating graph flows. -/
import P074OrientedFlow
import P074BoundaryAudit
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical

theorem complete55_actual_z3 :
    ∃ A,ExactOrientation (completeGraph (Fin 55)) Finset.univ A ∧
      OrientedBoundaryConnected Finset.univ A := by
  obtain ⟨hc,h2,hδ,_⟩ := complete55_positive
  apply order_ge55_original_z3_connected _ hc h2 ?_ (by simp)
  intro v
  rw [← SimpleGraph.ncard_neighborSet]
  have h := hδ v
  rw [← SimpleGraph.ncard_neighborSet] at h
  exact h

def clusterBoundary (v : Fin 14 × Fin 4) : Three :=
  if v=(0,0) then 1 else if v=(1,0) then -1 else 0

def clusterPart : Finset (Fin 14 × Fin 4) :=
  Finset.univ.filter (fun v=>v.1=0)

/-- The old 56-point claw-free, min-degree-three negative also lacks
   the full native boundary property, not just the K6 seed. -/
theorem cluster56_not_boundary_connected :
    ¬ZThreeConnectedOn cluster56 Finset.univ := by
  intro h
  have hb : (∑ v∈(Finset.univ : Finset (Fin 14 × Fin 4)),clusterBoundary v)=0 := by
    decide +kernel
  have hbS : (∑ v∈clusterPart,clusterBoundary v)=1 := by
    decide +kernel
  obtain ⟨f,hf,hfs,hdiv⟩ := h clusterBoundary hb
  have hdiff : ∀ v∈clusterPart,divOn clusterPart f v=clusterBoundary v := by
    intro v hv
    have hsum : divOn clusterPart f v=divOn Finset.univ f v := by
      unfold divOn
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      by_contra hn
      have hadj := ((hfs v w).mp hn).2.2
      have hV := (Finset.mem_filter.mp hv).2
      have hW : w.1=0 := hadj.1.symm.trans hV
      exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hW⟩)
    rw [hsum,hdiv v (Finset.mem_univ _)]
  have he : (∑ v∈clusterPart,divOn clusterPart f v)=1 := by
    calc
      (∑ v∈clusterPart,divOn clusterPart f v)=∑ v∈clusterPart,clusterBoundary v :=
        Finset.sum_congr rfl hdiff
      _ = 1 := hbS
  rw [divergence_total_zero clusterPart f hf] at he
  exact zero_ne_one he

theorem cluster56_no_original_z3 :
    ¬ ∃ A,ExactOrientation cluster56 Finset.univ A ∧ OrientedBoundaryConnected Finset.univ A := by
  rintro ⟨A,hA,h⟩
  exact cluster56_not_boundary_connected ((boundary_orientation_iff _ _ A hA).mpr h)

#check order_ge55_original_z3_connected
#check boundary_orientation_iff
#check even_cycle_signs
#check exterior_even_rim
#check absorb_even_rim
#print axioms divergence_total_zero
#print axioms boundary_extend
#print axioms absorb_one
#print axioms k5Block0
#print axioms k5Block1
#print axioms k5Block2
#print axioms k5_connected
#print axioms clique6_connected
#print axioms exterior_triangle_free
#print axioms exterior_exact_degrees
#print axioms exterior_fiber
#print axioms exterior_closed_even
#print axioms even_cycle_signs
#print axioms exterior_even_rim
#print axioms absorb_even_rim
#print axioms k6_seed_boundary_connected
#print axioms order_ge55_boundary_connected
#print axioms orientation_exists
#print axioms boundary_orientation_iff
#print axioms order_ge55_original_z3_connected
#print axioms complete55_actual_z3
#print axioms cluster56_not_boundary_connected
#print axioms cluster56_no_original_z3
#print axioms k5WrongMask
#print axioms odd_three_negative
end P074
