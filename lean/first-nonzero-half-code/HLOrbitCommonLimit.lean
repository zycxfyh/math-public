import Mathlib.Topology.Compactness.Compact
import Mathlib.Order.Filter.Ultrafilter.Basic

/- Candidate only: a common ultrafilter limit, requiring actual uniform
   compact containment for each evaluation. No lattice or cover theorem. -/
open Filter Set Topology
namespace HLHalf.CommonLimit

theorem common_limit {X Y : Type*} [TopologicalSpace Y]
    (U : Ultrafilter ℕ) (f : ℕ → X → Y)
    (hcompact : ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ j, f j x ∈ K) :
    ∃ g : X → Y, ∀ x, Tendsto (fun j => f j x) (U : Filter ℕ) (𝓝 (g x)) := by
  classical
  have hpoint : ∀ x, ∃ y, Tendsto (fun j => f j x) (U : Filter ℕ) (𝓝 y) := by
    intro x
    obtain ⟨K,hK,hmem⟩ := hcompact x
    obtain ⟨y,hy,hlim⟩ := hK.ultrafilter_le_nhds'
      (U.map (fun j => f j x)) (Filter.mem_map.2 (Filter.Eventually.of_forall hmem))
    exact ⟨y,hlim⟩
  choose g hg using hpoint
  exact ⟨g,hg⟩

theorem common_atTop_limit {X Y : Type*} [TopologicalSpace Y]
    (f : ℕ → X → Y)
    (hcompact : ∀ x, ∃ K : Set Y, IsCompact K ∧ ∀ j, f j x ∈ K) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ g : X → Y, ∀ x, Tendsto (fun j => f j x) (U : Filter ℕ) (𝓝 (g x)) := by
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  refine ⟨U,Ultrafilter.of_le _,?_⟩
  exact common_limit U f hcompact

-- Important distinction: this supplies a shared filter, not a simultaneous
-- convergent subsequence on an arbitrary uncountable index set.
#print axioms common_limit
#print axioms common_atTop_limit
end HLHalf.CommonLimit

