import LovaszFourNineUnionOrbitData
namespace LovaszMin.FourNineUnionOrbits
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open Classical BasisCatalog
noncomputable section

theorem group_injective0 : ∀ j : Fin 8,Function.Injective (permFn 0 j) := by
  decide +kernel
theorem group_root_fixed0 : ∀ j : Fin 8,∀ i : Test,permFn 0 j (root9 i)=root9 i := by
  decide +kernel
theorem group_primary0 : ∀ j : Fin 8,∀ v : W9,
    permFn 0 j (mt 0 (profileIndex 0) v)=mt 0 (profileIndex 0) (permFn 0 j v) := by
  decide +kernel
theorem rep_member0 : ∀ k : Index,rep 0 k∈representatives 0 := by
  decide +kernel
theorem orbit_transform0 : ∀ k : Index,∀ v : W9,
    permFn 0 (permIndex 0 k) (mt 1 (rep 0 k) v)=mt 1 k (permFn 0 (permIndex 0 k) v) := by
  decide +kernel

#print axioms orbit_transform0
end
end LovaszMin.FourNineUnionOrbits
