import HLOrbitCommonLimit
import Mathlib.Topology.Instances.Nat
open Filter Set Topology
open HLHalf.CommonLimit
#print axioms common_limit
#print axioms common_atTop_limit
-- The index can be arbitrary; this test uses all natural input points.
example : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
    ∃ g : ℕ → ℕ, ∀ x, Tendsto (fun _ : ℕ => x) (U : Filter ℕ) (𝓝 (g x)) := by
  apply common_atTop_limit (fun _ x : ℕ => x)
  intro x
  exact ⟨{x},isCompact_singleton,fun _ => by simp⟩

-- A sequence that escapes every compact set cannot be given a limit
-- along any ultrafilter extending atTop.
theorem no_unbounded_common_limit :
    ¬ (∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ g : Unit → ℕ, ∀ x, Tendsto (fun j : ℕ => j) (U : Filter ℕ) (𝓝 (g x))) := by
  rintro ⟨U,hU,g,hg⟩
  have hclose := Metric.tendsto_nhds.mp (hg ()) 1 zero_lt_one
  have hfar : ∀ᶠ j : ℕ in (U : Filter ℕ), g () + 1 ≤ j :=
    hU (eventually_ge_atTop (g () + 1))
  obtain ⟨j,hj,hk⟩ := (hclose.and hfar).exists
  exact (not_lt_of_ge (Nat.pairwise_one_le_dist (by omega))) hj
#print axioms no_unbounded_common_limit
