import HLOrbitSheets
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter Set Topology
namespace HLHalf.MetricTopology
open HLHalf.Round HLHalf.TupleLimit HLHalf.Sheets

theorem coord_dist_le_l1 (x y : Vec n) (i : Fin n) :
    dist (x i) (y i) ≤ l1 x y := by
  rw [Real.dist_eq]
  unfold l1
  exact Finset.single_le_sum (f := fun j : Fin n => |x j-y j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem tendsto_iff_l1_zero {I : Type*} {L : Filter I}
    {f : I → Vec n} {x : Vec n} :
    Tendsto f L (𝓝 x) ↔ Tendsto (fun j => l1 (f j) x) L (𝓝 0) := by
  constructor
  · intro h
    have ht := tendsto_l1 h (tendsto_const_nhds (x:=x))
    simpa only [(l1_eq_zero_iff x x).mpr rfl] using ht
  · intro h
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => coord_dist_le_l1 (f j) x i) h

theorem continuous_l1_const (x : Vec n) : Continuous (fun y : Vec n => l1 x y) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact tendsto_l1 tendsto_const_nhds tendsto_id

theorem isOpen_l1_ball (x : Vec n) (r : ℝ) :
    IsOpen {y : Vec n | l1 x y < r} :=
  isOpen_Iio.preimage (continuous_l1_const x)

-- General coordinate-topology continuity from a uniform L1 comparison.
theorem continuous_of_l1_control {X : Type*} [TopologicalSpace X]
    (f g : X → Vec n) (a : ℝ) (ha : 0 ≤ a) (hf : Continuous f)
    (h : ∀ x y, l1 (g x) (g y) ≤ a*l1 (f x) (f y)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_l1_zero.mpr
  have h0 := tendsto_iff_l1_zero.mp (hf.continuousAt (x:=x))
  have h1 : Tendsto (fun j => a*l1 (f j) (f x)) (𝓝 x) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h0
  exact squeeze_zero (fun j => l1_nonneg _ _) (fun j => h j x) h1

theorem continuous_orbit_map (g : Vec n → Vec n) (b : ℝ) (hb : 0 ≤ b)
    (hi : ∀ u v, l1 (g u) (g v) ≤ b*signedL1 u v) :
    Continuous g := by
  apply continuous_of_l1_control id g b hb continuous_id
  intro x y
  exact (hi x y).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)

#print axioms tendsto_iff_l1_zero
#print axioms continuous_l1_const
#print axioms isOpen_l1_ball
#print axioms continuous_of_l1_control
#print axioms continuous_orbit_map
end HLHalf.MetricTopology
