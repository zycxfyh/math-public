import LovaszFourNineUnionOrbitData
namespace LovaszMin.FourNineUnionOrbits
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open Classical BasisCatalog
noncomputable section

theorem group_injective2 : ∀ j : Fin 8,Function.Injective (permFn 2 j) := by
  decide +kernel
theorem group_root_fixed2 : ∀ j : Fin 8,∀ i : Test,permFn 2 j (root9 i)=root9 i := by
  decide +kernel
theorem group_primary2 : ∀ j : Fin 8,∀ v : W9,
    permFn 2 j (mt 0 (profileIndex 2) v)=mt 0 (profileIndex 2) (permFn 2 j v) := by
  decide +kernel
theorem rep_member2 : ∀ k : Index,rep 2 k∈representatives 2 := by
  decide +kernel
theorem orbit_transform2 : ∀ k : Index,∀ v : W9,
    permFn 2 (permIndex 2 k) (mt 1 (rep 2 k) v)=mt 1 k (permFn 2 (permIndex 2 k) v) := by
  decide +kernel

#print axioms orbit_transform2
end
end LovaszMin.FourNineUnionOrbits
