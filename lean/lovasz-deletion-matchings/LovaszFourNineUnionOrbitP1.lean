import LovaszFourNineUnionOrbitData
namespace LovaszMin.FourNineUnionOrbits
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open Classical BasisCatalog
noncomputable section

theorem group_injective1 : ∀ j : Fin 8,Function.Injective (permFn 1 j) := by
  decide +kernel
theorem group_root_fixed1 : ∀ j : Fin 8,∀ i : Test,permFn 1 j (root9 i)=root9 i := by
  decide +kernel
theorem group_primary1 : ∀ j : Fin 8,∀ v : W9,
    permFn 1 j (mt 0 (profileIndex 1) v)=mt 0 (profileIndex 1) (permFn 1 j v) := by
  decide +kernel
theorem rep_member1 : ∀ k : Index,rep 1 k∈representatives 1 := by
  decide +kernel
theorem orbit_transform1 : ∀ k : Index,∀ v : W9,
    permFn 1 (permIndex 1 k) (mt 1 (rep 1 k) v)=mt 1 k (permFn 1 (permIndex 1 k) v) := by
  decide +kernel

#print axioms orbit_transform1
end
end LovaszMin.FourNineUnionOrbits
