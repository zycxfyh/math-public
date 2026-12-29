import HLOrbitMetricTopology
open Filter Set Topology
open HLHalf.Round HLHalf.TupleLimit HLHalf.MetricTopology
example (x : Vec n) : Continuous (fun y : Vec n => l1 x y) :=
  continuous_l1_const x
example (x : Vec n) : IsOpen {y : Vec n | l1 x y < 1} :=
  isOpen_l1_ball x 1
example (f : ℕ → Vec n) (x : Vec n)
    (h : Tendsto (fun j => l1 (f j) x) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 x) := tendsto_iff_l1_zero.mpr h
example : ¬ (∀ x y : Vec 1, l1 x y = 0) := by
  intro h
  have hxy := h (fun _ => 1) (fun _ => 0)
  have hh := (l1_eq_zero_iff _ _).mp hxy
  have hcoord := congrFun hh (0 : Fin 1)
  norm_num at hcoord
#print axioms coord_dist_le_l1
#print axioms tendsto_iff_l1_zero
#print axioms continuous_l1_const
#print axioms isOpen_l1_ball
#print axioms continuous_of_l1_control
#print axioms continuous_orbit_map
