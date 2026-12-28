import LovaszFourNineUnionOrbitP0
import LovaszFourNineUnionOrbitP1
import LovaszFourNineUnionOrbitP2
namespace LovaszMin.FourNineUnionOrbits
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open Classical BasisCatalog
noncomputable section

theorem group_injective : ∀ p : Fin 3,∀ j : Fin 8,Function.Injective (permFn p j) := fin3Cases _ group_injective0 group_injective1 group_injective2
theorem group_root_fixed : ∀ p : Fin 3,∀ j : Fin 8,∀ i : Test,permFn p j (root9 i)=root9 i := fin3Cases _ group_root_fixed0 group_root_fixed1 group_root_fixed2
theorem group_primary : ∀ p : Fin 3,∀ j : Fin 8,∀ v : W9,
    permFn p j (mt 0 (profileIndex p) v)=mt 0 (profileIndex p) (permFn p j v) := fin3Cases _ group_primary0 group_primary1 group_primary2
theorem rep_member : ∀ p : Fin 3,∀ k : Index,rep p k∈representatives p := fin3Cases _ rep_member0 rep_member1 rep_member2
theorem orbit_transform : ∀ p : Fin 3,∀ k : Index,∀ v : W9,
    permFn p (permIndex p k) (mt 1 (rep p k) v)=mt 1 k (permFn p (permIndex p k) v) := fin3Cases _ orbit_transform0 orbit_transform1 orbit_transform2

def orbitPerm (p : Fin 3) (k : Index) : Equiv.Perm W9 :=
  Equiv.ofBijective (permFn p (permIndex p k))
    ⟨group_injective p _,Finite.surjective_of_injective (group_injective p _)⟩

theorem orbit_root (p : Fin 3) (k : Index) (i : Test) :
    orbitPerm p k (root9 i)=root9 i := group_root_fixed p _ i

theorem orbit_primary (p : Fin 3) (k : Index) :
    labelMate (orbitPerm p k) (mateAt 0 (profileIndex p))=mateAt 0 (profileIndex p) := by
  let e := orbitPerm p k
  funext v
  apply e.injective
  change e (e.symm (mateAt 0 (profileIndex p) (e v)))=e (mateAt 0 (profileIndex p) v)
  rw [e.apply_symm_apply]
  change mateAt 0 (profileIndex p) (permFn p (permIndex p k) v)=
    permFn p (permIndex p k) (mateAt 0 (profileIndex p) v)
  have h := group_primary p (permIndex p k) v
  simpa only [mt_eq] using h.symm

theorem orbit_second (p : Fin 3) (k : Index) :
    labelMate (orbitPerm p k) (mateAt 1 k)=mateAt 1 (rep p k) := by
  let e := orbitPerm p k
  funext v
  apply e.injective
  change e (e.symm (mateAt 1 k (e v)))=e (mateAt 1 (rep p k) v)
  rw [e.apply_symm_apply]
  change mateAt 1 k (permFn p (permIndex p k) v)=
    permFn p (permIndex p k) (mateAt 1 (rep p k) v)
  have h := orbit_transform p k v
  simpa only [mt_eq] using h.symm

#print axioms group_injective
#print axioms orbit_transform
#print axioms rep_member
#print axioms orbit_primary
#print axioms orbit_second
end
end LovaszMin.FourNineUnionOrbits

