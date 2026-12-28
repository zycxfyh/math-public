/- P029: exhaustive (3,2) native action-space dichotomy.
   Candidate next to the nine kernel-qualified modules; NOT YET COMPILED.
   No assumption that initially selected rank-one maps span the action space. -/
import SplitThreeActualCases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
namespace P029.ExhaustiveNormalForms
open P029.NativeCriterion P029.NativeNormalForms
variable {k : Type*} [Field k]

def e0 : Fin 2 → k := Pi.single 0 1
def e1 : Fin 2 → k := Pi.single 1 1

theorem e0_ne : (e0 : Fin 2 → k) ≠ 0 := by
  intro h
  simpa [e0] using congrFun h 0
theorem e1_ne : (e1 : Fin 2 → k) ≠ 0 := by
  intro h
  simpa [e1] using congrFun h 1
theorem e01_ne : (e0+e1 : Fin 2 → k) ≠ 0 := by
  intro h
  simpa [e0,e1] using congrFun h 0

/-- Extract the three actual nonzero rank-one maps and their row functionals
    from line coverage, using evaluation at native coordinate basis vectors. -/
theorem extract_three (T : Submodule k (M23 k))
    (hl : ∀ w : Fin 2 → k,w ≠ 0 → LineRealized (T : Set (M23 k)) w) :
    ∃ a b c : Fin 3 → k, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      firstMap a ∈ T ∧ secondMap b ∈ T ∧ bothMap c ∈ T := by
  classical
  obtain ⟨h0,h0T,⟨x0,h0x⟩,h0line⟩ := hl e0 e0_ne
  obtain ⟨h1,h1T,⟨x1,h1x⟩,h1line⟩ := hl e1 e1_ne
  obtain ⟨h2,h2T,⟨x2,h2x⟩,h2line⟩ := hl (e0+e1) e01_ne
  let a : Fin 3 → k := fun j=>h0 0 j
  let b : Fin 3 → k := fun j=>h1 1 j
  let c : Fin 3 → k := fun j=>h2 0 j
  have hz0 : ∀ j,h0 1 j=0 := by
    intro j
    obtain ⟨d,hd⟩ := h0line (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hd
    simpa [Matrix.col,e0,Pi.smul_apply] using congrFun hd 1
  have hz1 : ∀ j,h1 0 j=0 := by
    intro j
    obtain ⟨d,hd⟩ := h1line (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hd
    simpa [Matrix.col,e1,Pi.smul_apply] using congrFun hd 0
  have h2row : ∀ j,h2 0 j=h2 1 j := by
    intro j
    obtain ⟨d,hd⟩ := h2line (Pi.single j 1)
    rw [Matrix.mulVec_single_one] at hd
    have ha : h2 0 j=d := by simpa [Matrix.col,e0,e1,Pi.smul_apply,smul_eq_mul] using congrFun hd 0
    have hb : h2 1 j=d := by simpa [Matrix.col,e0,e1,Pi.smul_apply,smul_eq_mul] using congrFun hd 1
    exact ha.trans hb.symm
  have ea : h0=firstMap a := by
    ext i j
    fin_cases i <;> simp [firstMap,a,hz0]
  have eb : h1=secondMap b := by
    ext i j
    fin_cases i <;> simp [secondMap,b,hz1]
  have ec : h2=bothMap c := by
    ext i j
    fin_cases i <;> simp [bothMap,c,h2row]
  have na : a≠0 := by
    intro h
    have q : firstMap a=0 := by rw [h]; ext i j; simp [firstMap]
    rw [ea,q,Matrix.zero_mulVec] at h0x
    exact e0_ne h0x.symm
  have nb : b≠0 := by
    intro h
    have q : secondMap b=0 := by rw [h]; ext i j; simp [secondMap]
    rw [eb,q,Matrix.zero_mulVec] at h1x
    exact e1_ne h1x.symm
  have nc : c≠0 := by
    intro h
    have q : bothMap c=0 := by rw [h]; ext i j; simp [bothMap]
    rw [ec,q,Matrix.zero_mulVec] at h2x
    exact e01_ne h2x.symm
  exact ⟨a,b,c,na,nb,nc,ea ▸ h0T,eb ▸ h1T,ec ▸ h2T⟩

def combine3 (T : Submodule k (M23 k)) (A B C : T) : (Fin 3 → k) →ₗ[k] T where
  toFun z := z 0 • A + z 1 • B + z 2 • C
  map_add' x y := by
    simp only [Pi.add_apply,add_smul]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_add,RingHom.id_apply]

def combine2 (T : Submodule k (M23 k)) (A B : T) : (Fin 2 → k) →ₗ[k] T where
  toFun z := z 0 • A + z 1 • B
  map_add' x y := by
    simp only [Pi.add_apply,add_smul]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_add,RingHom.id_apply]

/-- Turn native dimension-three injectivity into the needed literal span
    statement that the previous verified normalization lemmas consume. -/
theorem span_of_independent_three (T : Submodule k (M23 k))
    (hT : Module.finrank k T=3) (A B C : T)
    (hi : Function.Injective (combine3 T A B C)) :
    ∀ h : M23 k,h∈T ↔ ∃ s t v : k,h=s • A.val+t • B.val+v • C.val := by
  have hd : Module.finrank k (Fin 3 → k)=Module.finrank k T := by simp [hT]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  intro h
  constructor
  · intro hh
    obtain ⟨z,hz⟩ := hs ⟨h,hh⟩
    exact ⟨z 0,z 1,z 2,(congrArg Subtype.val hz).symm⟩
  · rintro ⟨s,t,v,rfl⟩
    exact T.add_mem (T.add_mem (T.smul_mem s A.property) (T.smul_mem t B.property))
      (T.smul_mem v C.property)

theorem nonzero_kernel_of_noninjective {X : Type*} [AddCommGroup X] [Module k X]
    (L : (Fin 3 → k) →ₗ[k] X) (hn : ¬Function.Injective L) :
    ∃ z : Fin 3 → k,z≠0 ∧ L z=0 := by
  by_contra no
  apply hn
  intro x y h
  apply sub_eq_zero.mp
  by_contra hz
  exact no ⟨x-y,hz,by rw [map_sub,h,sub_self]⟩

theorem coefficient_zero (a : Fin 3 → k) (ha : a≠0) (s : k)
    (h : ∀ j,s*a j=0) : s=0 := by
  by_contra hs
  apply ha
  funext j
  exact (mul_eq_zero.mp (h j)).resolve_left hs

/-- A dependent triple of nonzero distinct-image rank-one maps forces the
    first two rows to share their functional (up to a nonzero scalar).
    The consequence supplied to the next lemma is literal plane inclusion. -/
theorem shared_functional_plane (T : Submodule k (M23 k))
    (a b c : Fin 3 → k) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hA : firstMap a∈T) (hB : secondMap b∈T) (hC : bothMap c∈T)
    (hn : ¬Function.Injective (combine3 T ⟨firstMap a,hA⟩ ⟨secondMap b,hB⟩ ⟨bothMap c,hC⟩)) :
    secondMap a∈T := by
  obtain ⟨z,hz,hrel⟩ := nonzero_kernel_of_noninjective _ hn
  have H : z 0 • firstMap a+z 1 • secondMap b+z 2 • bothMap c=0 :=
    congrArg Subtype.val hrel
  have r0 : ∀ j,z 0*a j+z 2*c j=0 := by
    intro j
    simpa [firstMap,secondMap,bothMap,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun H 0) j
  have r1 : ∀ j,z 1*b j+z 2*c j=0 := by
    intro j
    simpa [firstMap,secondMap,bothMap,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun H 1) j
  have hv : z 2≠0 := by
    intro h2
    have h0 := coefficient_zero a ha (z 0) (fun j=>by simpa [h2] using r0 j)
    have h1 := coefficient_zero b hb (z 1) (fun j=>by simpa [h2] using r1 j)
    apply hz
    funext i
    fin_cases i <;> simp [h0,h1,h2]
  have hs : z 0≠0 := by
    intro h0
    exact hv (coefficient_zero c hc (z 2) (fun j=>by simpa [h0] using r0 j))
  have hscale : z 0 • secondMap a=z 1 • secondMap b := by
    ext i j
    fin_cases i
    · simp [secondMap]
    · simp [secondMap,Matrix.smul_apply,smul_eq_mul]
      exact add_right_cancel ((r0 j).trans (r1 j).symm)
  have hm := T.smul_mem ((z 0)⁻¹) (T.smul_mem (z 1) hB)
  rw [← hscale,smul_smul,inv_mul_cancel₀ hs,one_smul] at hm
  exact hm

/-- In dimension three the plane of maps into W with the common row cannot
    exhaust T. Choose a genuine g outside it and show the new triple has
    trivial kernel, using that g cannot be a linear combination of the plane. -/
theorem extend_plane_to_span (T : Submodule k (M23 k)) (hT : Module.finrank k T=3)
    (a : Fin 3 → k) (ha : a≠0) (hA : firstMap a∈T) (hB : secondMap a∈T) :
    ∃ g : M23 k,g∈T ∧
      ∀ h : M23 k,h∈T ↔ ∃ s t v : k,h=s • firstMap a+t • secondMap a+v • g := by
  classical
  let A : T := ⟨firstMap a,hA⟩
  let B : T := ⟨secondMap a,hB⟩
  let L := combine2 T A B
  have hn : ¬Function.Surjective L := by
    intro hs
    have hr : Module.finrank k L.range ≤ Module.finrank k (Fin 2 → k) :=
      LinearMap.finrank_range_le L
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,hT] at hr
    simp at hr
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨g,hg⟩ := hn
  have hi : Function.Injective (combine3 T A B g) := by
    by_contra h
    obtain ⟨z,hz,hz0⟩ := nonzero_kernel_of_noninjective _ h
    change z 0 • A+z 1 • B+z 2 • g=0 at hz0
    have hv : z 2=0 := by
      by_contra hv
      apply hg ![-z 0/z 2,-z 1/z 2]
      have he : z 2 • g= -(z 0 • A+z 1 • B) := by
        have hh := congrArg (fun q : T => q-(z 0 • A+z 1 • B)) hz0
        abel_nf at hh ⊢
        exact hh
      calc
        L ![-z 0/z 2,-z 1/z 2] = -(z 2)⁻¹ • (z 0 • A+z 1 • B) := by
          change (-z 0/z 2) • A+(-z 1/z 2) • B=(-(z 2)⁻¹) • (z 0 • A+z 1 • B)
          rw [smul_add,smul_smul,smul_smul]
          congr 1 <;> congr 1 <;> ring
        _ = (z 2)⁻¹ • (z 2 • g) := by rw [he]; simp <;> abel
        _ = g := by rw [smul_smul,inv_mul_cancel₀ hv,one_smul]
    have hm : z 0 • firstMap a+z 1 • secondMap a=0 := by
      have hh := congrArg Subtype.val hz0
      simpa [A,B,hv] using hh
    have h0 := coefficient_zero a ha (z 0) (fun j=>by
      simpa [firstMap,secondMap,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hm 0) j)
    have h1 := coefficient_zero a ha (z 1) (fun j=>by
      simpa [firstMap,secondMap,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hm 1) j)
    apply hz
    funext i
    fin_cases i <;> simp [h0,h1,hv]
  exact ⟨g.val,g.property,span_of_independent_three T hT A B g hi⟩

/-- Exhaustive dichotomy is now a theorem about all covered 3-dimensional
    native action spaces, not a premise of the conditional normalizations. -/
theorem exhaustive_normal_forms (T : Submodule k (M23 k))
    (hT : Module.finrank k T=3)
    (hL : ∀ w : Fin 2 → k,w≠0 → LineRealized (T : Set (M23 k)) w)
    (hK : CommonKernelZero (T : Set (M23 k))) :
    (∃ R : M33 k,IsUnit R ∧ ∀ h : M23 k,h∈T ↔
      ∃ s t v : k,h=independentForm s t v*R) ∨
    (∃ R : M33 k,IsUnit R ∧ ∀ h : M23 k,h∈T ↔
      ∃ s t v : k,h=dependentForm s t v*R) := by
  classical
  obtain ⟨a,b,c,ha,hb,hc,hA,hB,hC⟩ := extract_three T hL
  by_cases hi : Function.Injective (combine3 T ⟨firstMap a,hA⟩ ⟨secondMap b,hB⟩ ⟨bothMap c,hC⟩)
  · left
    exact independent_normalization a b c hK
      (span_of_independent_three T hT _ _ _ hi)
  · right
    have hB' := shared_functional_plane T a b c ha hb hc hA hB hC hi
    obtain ⟨g,hg,hspan⟩ := extend_plane_to_span T hT a ha hA hB'
    exact dependent_normalization a g hK hspan

#print axioms extract_three
#print axioms shared_functional_plane
#print axioms extend_plane_to_span
#print axioms exhaustive_normal_forms
end P029.ExhaustiveNormalForms
