/- Actual binary independent-3-by-2 stabilizer. The three seed directions
   are the three nonzero vectors of F2^2; the right permutation is forced
   by the left unit. No full matrix-space or stabilizer enumeration. -/
import SplitThreeDependentCount
set_option autoImplicit false
namespace P029.IndependentCount
open P029.NativeCriterion P029.NativeNormalForms P029.SplitRing
open P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.DependentStab
abbrev F := ZMod 2

def seed (j : Fin 3) : W F := ![![1,0],![0,1],![1,1]] j

theorem seed_ne : ∀ j : Fin 3,seed j ≠ 0 := by decide +kernel
theorem seed_injective : Function.Injective seed := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel
theorem seed_surjective_nonzero : ∀ w : W F,w≠0 → ∃ j : Fin 3,seed j=w := by decide +kernel

theorem binary_nonzero_one (x : F) (h:x≠0) : x=1 := by
  fin_cases x
  · exact (h rfl).elim
  · rfl

def indRho : H F →ₗ[F] Rect F 3 where
  toFun a := independentForm (a 0) (a 1) (a 2)
  map_add' a b := by ext i j; fin_cases i <;> fin_cases j <;> simp [independentForm]
  map_smul' r a := by ext i j; fin_cases i <;> fin_cases j <;> simp [independentForm]

theorem indRho_inj : Function.Injective indRho := by
  intro a b he
  funext i
  fin_cases i
  · exact congrFun (congrFun he 0) 0
  · exact congrFun (congrFun he 1) 1
  · exact congrFun (congrFun he 0) 2

def indT : Submodule F (Rect F 3) := indRho.range

theorem ind_mem (h : Rect F 3) : h∈indT ↔ ∃ s t v : F,h=independentForm s t v := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a 0,a 1,a 2,rfl⟩
  · rintro ⟨s,t,v,rfl⟩
    exact ⟨![s,t,v],rfl⟩

def basis (j : Fin 3) : Rect F 3 :=
  Matrix.vecMulVec (seed j) (Pi.single j 1)

theorem basis_eq (j : Fin 3) : basis j=indRho (Pi.single j 1) := by
  ext i l
  fin_cases j <;> fin_cases i <;> fin_cases l <;> simp [basis,seed,indRho,independentForm,Matrix.vecMulVec_apply]

theorem basis_mem (j : Fin 3) : basis j∈indT := by
  rw [basis_eq]
  exact ⟨_,rfl⟩

theorem ind_col (s t v : F) (j : Fin 3) :
    (independentForm s t v).col j=(![s,t,v] j) • seed j := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [independentForm,seed,Matrix.col,Pi.smul_apply]

theorem basis_action (j : Fin 3) (x : U F 3) :
    (basis j).mulVec x=x j • seed j := by
  rw [basis,Matrix.vecMulVec_mulVec,dotProduct_comm,dotProduct_single,mul_one,op_smul_eq_smul]

theorem ind_line (w : W F) (hw:w≠0) : LineRealized (indT : Set (Rect F 3)) w := by
  obtain ⟨j,rfl⟩ := seed_surjective_nonzero w hw
  refine ⟨basis j,basis_mem j,⟨Pi.single j 1,?_⟩,?_⟩
  · rw [basis_action]
    simp
  · intro x
    exact ⟨x j,basis_action j x⟩

theorem ind_kernel : CommonKernelZero (indT : Set (Rect F 3)) := by
  intro x hx
  funext j
  by_contra hn
  have he := hx (basis j) (basis_mem j)
  rw [basis_action,binary_nonzero_one (x j) hn,one_smul] at he
  exact seed_ne j he

theorem unit_seed_ne (Q : GL2 F) (j : Fin 3) : Q.val.mulVec (seed j)≠0 := by
  intro h
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr Q.isUnit
  exact seed_ne j (hi (h.trans (Matrix.mulVec_zero Q.val).symm))

noncomputable def seedTarget (Q : GL2 F) (j : Fin 3) : Fin 3 :=
  Classical.choose (seed_surjective_nonzero _ (unit_seed_ne Q j))

theorem seedTarget_spec (Q : GL2 F) (j : Fin 3) :
    seed (seedTarget Q j)=Q.val.mulVec (seed j) :=
  Classical.choose_spec (seed_surjective_nonzero _ (unit_seed_ne Q j))

theorem seedTarget_inj (Q : GL2 F) : Function.Injective (seedTarget Q) := by
  intro a b h
  have he := congrArg seed h
  rw [seedTarget_spec,seedTarget_spec] at he
  exact seed_injective (Matrix.mulVec_injective_iff_isUnit.mpr Q.isUnit he)

noncomputable def permutation (Q : GL2 F) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (seedTarget Q)
    ⟨seedTarget_inj Q,Finite.injective_iff_surjective.mp (seedTarget_inj Q)⟩

def permB (p : Equiv.Perm (Fin 3)) : M33 F := fun j=>Pi.single (p j) 1

theorem permB_apply (p : Equiv.Perm (Fin 3)) (x : U F 3) :
    (permB p).mulVec x=x ∘ p := by
  ext j
  change dotProduct (Pi.single (p j) 1) x=x (p j)
  simp

theorem permB_unit (p : Equiv.Perm (Fin 3)) : IsUnit (permB p) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  rw [permB_apply,permB_apply] at he
  funext j
  simpa using congrFun he (p.symm j)

theorem row_unit_nonzero (B : GL3 F) (j : Fin 3) : ∃ l : Fin 3,B.val j l≠0 := by
  by_contra! h
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr B.isUnit (Pi.single j 1)
  have he := congrFun hx j
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,h] at he

theorem product_basis (Q : GL2 F) (B : GL3 F) (j l : Fin 3) :
    (Q.val*basis j*B.val).col l=(B.val j l) • (Q.val.mulVec (seed j)) := by
  rw [basis,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.single_one_vecMul]
  ext i
  simp [Matrix.col,Matrix.vecMulVec_apply,Pi.smul_apply,mul_comm]

theorem forced_permutation (g : LR F 3) (hg:g∈SpaceStab indT) :
    (g.1⁻¹).val=permB (permutation g.2) := by
  let B:=g.1⁻¹
  let Q:=g.2
  ext j l
  obtain ⟨s,t,v,he⟩ := (ind_mem _).mp ((hg (basis j)).mp (basis_mem j))
  change Q.val*basis j*B.val=independentForm s t v at he
  have col (l : Fin 3) :
      B.val j l • seed (seedTarget Q j)=(![s,t,v] l) • seed l := by
    rw [seedTarget_spec,← product_basis,he,ind_col]
  have positive (l : Fin 3) (h:B.val j l≠0) : l=seedTarget Q j := by
    have h' := col l
    rw [binary_nonzero_one _ h,one_smul] at h'
    have hn : ![s,t,v] l≠0 := by
      intro hz
      rw [hz,zero_smul] at h'
      exact seed_ne _ h'
    rw [binary_nonzero_one _ hn,one_smul] at h'
    exact (seed_injective h').symm
  by_cases h:l=seedTarget Q j
  · obtain ⟨l',hl'⟩ := row_unit_nonzero B j
    have eq : l'=l := (positive l' hl').trans h.symm
    subst l'
    change B.val j l=(Pi.single (seedTarget Q j) (1:F) : Fin 3 → F) l
    rw [binary_nonzero_one _ hl']
    simp [h]
  · have hz : B.val j l=0 := by
      by_contra hn
      exact h (positive l hn)
    change B.val j l=(Pi.single (seedTarget Q j) (1:F) : Fin 3 → F) l
    rw [hz,Pi.single_eq_of_ne h]

noncomputable def permBunit (Q : GL2 F) : GL3 F :=
  (permB_unit (permutation Q)).unit

theorem permBunit_val (Q : GL2 F) : (permBunit Q).val=permB (permutation Q) :=
  (permB_unit (permutation Q)).unit_spec

theorem perm_basis (Q : GL2 F) (j : Fin 3) :
    Q.val*basis j*(permBunit Q).val=basis (seedTarget Q j) := by
  ext i l
  have he := congrFun (product_basis Q (permBunit Q) j l) i
  rw [← seedTarget_spec,permBunit_val] at he
  simp [Matrix.col,permB,permutation,basis,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm] at he ⊢
  exact he

theorem pack_stabilizes (Q : GL2 F) : ((permBunit Q)⁻¹,Q)∈SpaceStab indT := by
  apply forward_stabilizes
  intro h hh
  obtain ⟨s,t,v,rfl⟩ := (ind_mem h).mp hh
  have he : independentForm s t v=s • basis 0+t • basis 1+v • basis 2 := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,basis,Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [independentForm,seed]
  rw [he]
  change (onLinear ((permBunit Q)⁻¹,Q)) (s • basis 0+t • basis 1+v • basis 2)∈indT
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  have each (j : Fin 3) : onLinear ((permBunit Q)⁻¹,Q) (basis j)∈indT := by
    change Q.val*basis j*(((permBunit Q)⁻¹)⁻¹).val∈indT
    rw [inv_inv,perm_basis]
    exact basis_mem _
  exact indT.add_mem (indT.add_mem (indT.smul_mem s (each 0)) (indT.smul_mem t (each 1))) (indT.smul_mem v (each 2))

/-- Projection to Q is the actual native stabilizer bijection. -/
noncomputable def independent_stab_equiv : SpaceStab indT ≃ GL2 F :=
  Equiv.ofBijective (fun g=>g.val.2) ⟨by
    intro g h he
    change g.val.2=h.val.2 at he
    have hp : (g.val.1⁻¹).val=(h.val.1⁻¹).val := by
      rw [forced_permutation g.val g.property,forced_permutation h.val h.property,he]
    have hunit : g.val.1⁻¹=h.val.1⁻¹ := Units.ext hp
    exact Subtype.ext (Prod.ext (inv_injective hunit) he),
    fun Q=>⟨⟨((permBunit Q)⁻¹,Q),pack_stabilizes Q⟩,rfl⟩⟩

theorem independent_stabilizer_card : Nat.card (SpaceStab indT)=6 := by
  rw [Nat.card_congr independent_stab_equiv,Matrix.card_GL_field]
  norm_num [ZMod.card,Fin.prod_univ_succ]

theorem independent_binary_class_count : Nat.card (FixedClasses indT)=28 :=
  binary_classes_of_native_stabilizer indT ⟨indRho,indRho_inj,rfl⟩
    ind_line ind_kernel 6 (by decide) independent_stabilizer_card

#print axioms forced_permutation
#print axioms independent_stab_equiv
#print axioms independent_stabilizer_card
#print axioms independent_binary_class_count
end P029.IndependentCount
