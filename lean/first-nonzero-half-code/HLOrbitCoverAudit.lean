import HLOrbitCover
import HLOrbitLimitOnto
open Filter Set Topology
open HLHalf.Round HLHalf.TupleLimit HLHalf.Cover HLHalf.Sheets HLHalf.MetricTopology
open HLHalf.LimitOnto
-- Fresh direct consumer of the original covering-map interface.
example (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (bounds : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
       l1 (g x) (g y) ≤ b*signedL1 x y)
    (origin : g 0 = 0) (nonneg : ∀ x i, 0 ≤ g x i)
    (onto : ∀ y : Vec n, (∀ i, 0 ≤ y i) → ∃ z, g z = y) :
    IsCoveringMap (puncturedMap g a b ha bounds origin nonneg) :=
  punctured_cover g a b ha hb bounds origin nonneg onto
-- Independent sign flips in dimension two have positive orbit distance,
-- though coordinatewise absolute value identifies them.
example :
    let x : Vec 2 := fun _ => 1
    let y : Vec 2 := fun i => if i = 0 then 1 else -1
    (fun i => |x i|) = (fun i => |y i|) ∧ signedL1 x y = 2 := by
  dsimp
  constructor
  · funext i
    fin_cases i <;> norm_num
  · norm_num [signedL1, l1, Fin.sum_univ_two]
-- Puncture cannot be removed from the two distinct sheets.
example : l1 (0 : Vec n) (-0) = 0 := by simp [l1]
#print axioms nonzero_image
#print axioms punctured_cover
#print axioms continuous_orbit_map
#print axioms common_rounded_limit_onto
