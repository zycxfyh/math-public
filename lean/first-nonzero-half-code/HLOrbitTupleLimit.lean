import HLOrbitPreimage
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Group

/- Candidate, not checked. Existing finite L1/orbit functions imported unchanged. -/
open Filter Set Topology
open scoped BigOperators
namespace HLHalf.TupleLimit
open HLHalf.Round HLHalf.Preimage

theorem coord_le_size (x : Vec n) (i : Fin n) : |x i| ≤ size x := by
  unfold size l1
  simp only [Pi.zero_apply, sub_zero]
  exact Finset.single_le_sum (f := fun k : Fin n => |x k|)
    (fun k _ => abs_nonneg (x k)) (Finset.mem_univ i)

theorem compact_box (R : ℝ) :
    IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R)) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem size_bounded_compact {I : Type*} (f : I → Vec n) (R : ℝ)
    (h : ∀ j, size (f j) ≤ R) :
    ∃ K : Set (Vec n), IsCompact K ∧ ∀ j, f j ∈ K := by
  refine ⟨Set.pi Set.univ (fun _ : Fin n => Set.Icc (-R) R),compact_box R,?_⟩
  intro j i _
  exact abs_le.mp ((coord_le_size (f j) i).trans (h j))

theorem l1_eq_zero_iff (x y : Vec n) : l1 x y = 0 ↔ x = y := by
  constructor
  · intro hz
    funext i
    have h : |x i - y i| ≤ l1 x y := by
      unfold l1
      exact Finset.single_le_sum (f := fun k : Fin n => |x k - y k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    rw [hz] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · rintro rfl
    simp [l1]

theorem signedL1_nonneg (x y : Vec n) : 0 ≤ signedL1 x y :=
  le_min (l1_nonneg x y) (l1_nonneg x (-y))

theorem signedL1_eq_zero_iff (x y : Vec n) :
    signedL1 x y = 0 ↔ x = y ∨ x = -y := by
  unfold signedL1
  constructor
  · intro hz
    rcases le_total (l1 x y) (l1 x (-y)) with h|h
    · rw [min_eq_left h] at hz
      exact Or.inl ((l1_eq_zero_iff _ _).mp hz)
    · rw [min_eq_right h] at hz
      exact Or.inr ((l1_eq_zero_iff _ _).mp hz)
  · rintro (h|h)
    · rw [(l1_eq_zero_iff _ _).mpr h, min_eq_left (l1_nonneg _ _)]
    · rw [(l1_eq_zero_iff _ _).mpr h, min_eq_right (l1_nonneg _ _)]

theorem tendsto_l1 {I : Type*} {L : Filter I}
    {u v : I → Vec n} {x y : Vec n}
    (hu : Tendsto u L (𝓝 x)) (hv : Tendsto v L (𝓝 y)) :
    Tendsto (fun j => l1 (u j) (v j)) L (𝓝 (l1 x y)) := by
  unfold l1
  apply tendsto_finsetSum
  intro i _
  exact ((tendsto_pi_nhds.mp hu i).sub (tendsto_pi_nhds.mp hv i)).abs

theorem tendsto_signedL1 {I : Type*} {L : Filter I}
    {u v : I → Vec n} {x y : Vec n}
    (hu : Tendsto u L (𝓝 x)) (hv : Tendsto v L (𝓝 y)) :
    Tendsto (fun j => signedL1 (u j) (v j)) L (𝓝 (signedL1 x y)) := by
  have hn : Tendsto (fun j => -v j) L (𝓝 (-y)) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hv i).neg
  exact (tendsto_l1 hu hv).min (tendsto_l1 hu hn)

theorem limit_nonneg {I : Type*} {L : Filter I} [NeBot L]
    {u : I → Vec n} {x : Vec n}
    (hu : Tendsto u L (𝓝 x)) (h : ∀ j i, 0 ≤ u j i) :
    ∀ i, 0 ≤ x i := by
  intro i
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pi_nhds.mp hu i) (fun j => h j i)

#print axioms compact_box
#print axioms size_bounded_compact
#print axioms l1_eq_zero_iff
#print axioms signedL1_eq_zero_iff
#print axioms tendsto_l1
#print axioms tendsto_signedL1
#print axioms limit_nonneg
end HLHalf.TupleLimit

