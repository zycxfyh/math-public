/- Native isomorphism g|ker(a) in the dependent (3,2) branch.
   Uncompiled candidate. Derive from the SAME already verified factorization
   unit lemma, without introducing a separate rank assumption. -/
import SplitThreeExhaustiveNormalForms
set_option autoImplicit false
namespace P029.SharedKernel
open P029.NativeCriterion P029.NativeNormalForms

variable {k : Type*} [Field k]

def dotLin (a : Fin 3 → k) : (Fin 3 → k) →ₗ[k] k where
  toFun := dotProduct a
  map_add' x y := by simp [dotProduct_add]
  map_smul' r x := by simp [dotProduct_smul]

theorem rowMatrix_apply (a : Fin 3 → k) (g : M23 k) (x : Fin 3 → k) :
    (rows3 a (fun j=>g 0 j) (fun j=>g 1 j)).mulVec x =
      ![dotProduct a x,g.mulVec x 0,g.mulVec x 1] := by
  ext i
  fin_cases i <;> simp [rows3,Matrix.mulVec,dotProduct]

theorem shared_kernel_isomorphism (T : Set (M23 k)) (a : Fin 3 → k) (g : M23 k)
    (hK : CommonKernelZero T)
    (hspan : ∀ h : M23 k,h∈T ↔ ∃ s t v : k,
      h=s • firstMap a+t • secondMap a+v • g) :
    Function.Bijective (g.mulVecLin.comp (dotLin a).ker.subtype) := by
  let R := rows3 a (fun j=>g 0 j) (fun j=>g 1 j)
  have hRu : IsUnit R := by
    apply unit_of_common_kernel_factor R hK
    intro h hh
    obtain ⟨s,t,v,he⟩ := (hspan h).mp hh
    exact ⟨dependentForm s t v,he.trans (dependent_factorization a g s t v)⟩
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply Matrix.mulVec_injective_iff_isUnit.mpr hRu
    rw [rowMatrix_apply,rowMatrix_apply]
    have hx : dotProduct a x.val=0 := x.property
    have hy : dotProduct a y.val=0 := y.property
    change g.mulVec x.val=g.mulVec y.val at hxy
    simp [hx,hy,hxy]
  · intro w
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hRu ![0,w 0,w 1]
    change (rows3 a (fun j=>g 0 j) (fun j=>g 1 j)).mulVec x=![0,w 0,w 1] at hx
    rw [rowMatrix_apply] at hx
    have ha : dotProduct a x=0 := by simpa using congrFun hx 0
    refine ⟨⟨x,ha⟩,?_⟩
    change g.mulVec x=w
    ext i
    fin_cases i
    · simpa using congrFun hx 1
    · simpa using congrFun hx 2

noncomputable def shared_kernel_equiv (T : Set (M23 k)) (a : Fin 3 → k) (g : M23 k)
    (hK : CommonKernelZero T)
    (hspan : ∀ h : M23 k,h∈T ↔ ∃ s t v : k,
      h=s • firstMap a+t • secondMap a+v • g) :
    (dotLin a).ker ≃ₗ[k] (Fin 2 → k) :=
  LinearEquiv.ofBijective (g.mulVecLin.comp (dotLin a).ker.subtype)
    (shared_kernel_isomorphism T a g hK hspan)

#print axioms shared_kernel_isomorphism
#print axioms shared_kernel_equiv
end P029.SharedKernel
