import RankFiveInvariantTransfer
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace RankFiveEigenline
open RankFiveAffineRelation RankFiveInvariantTransfer
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two points are chosen from {1,-1,2}. The characteristic assumptions
therefore suffice without an abstract infinite-set argument. -/
theorem two_generic (a ε : K) (ha : a≠0) (hTwo : (2:K)≠0) (hThree : (3:K)≠0) :
    ∃b c : K,b≠0 ∧ c≠0 ∧ b≠c ∧
      a+(2*ε-1)*b≠0 ∧ a+(2*ε-1)*c≠0 := by
  have noBoth (b c : K) (hne : b≠c)
      (hb : a+(2*ε-1)*b=0) (hc : a+(2*ε-1)*c=0) : False := by
    have hp : (2*ε-1)*(b-c)=0 := by linear_combination hb-hc
    have hz := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hne)
    exact ha (by simpa [hz] using hb)
  have h1m : (1:K)≠ -1 := by
    intro h
    apply hTwo
    linear_combination h
  have h12 : (1:K)≠2 := by
    intro h
    have hz : (1:K)=0 := by linear_combination -h
    exact one_ne_zero hz
  have hm2 : (-1:K)≠2 := by
    intro h
    apply hThree
    linear_combination -h
  by_cases h1 : a+(2*ε-1)*(1:K)=0
  · have hm : a+(2*ε-1)*(-1:K)≠0 := fun h=>noBoth 1 (-1) h1m h1 h
    have h2 : a+(2*ε-1)*(2:K)≠0 := fun h=>noBoth 1 2 h12 h1 h
    exact ⟨-1,2,neg_ne_zero.mpr one_ne_zero,hTwo,hm2,hm,h2⟩
  · by_cases hm : a+(2*ε-1)*(-1:K)=0
    · have h2 : a+(2*ε-1)*(2:K)≠0 := fun h=>noBoth (-1) 2 hm2 hm h
      exact ⟨1,2,one_ne_zero,hTwo,h12,h1,h2⟩
    · exact ⟨1,-1,one_ne_zero,neg_ne_zero.mpr one_ne_zero,h1m,h1,hm⟩

theorem nonzero_kernel [Nontrivial V] (A : Module.End K V) (h : FourZero A) :
    ∃w : V,w≠0 ∧ A w=0 := by
  obtain ⟨w,hw⟩:=exists_ne (0:V)
  by_cases h1:A w=0
  · exact ⟨w,hw,h1⟩
  by_cases h2:A (A w)=0
  · exact ⟨A w,h1,h2⟩
  by_cases h3:A (A (A w))=0
  · exact ⟨A (A w),h2,h3⟩
  exact ⟨A (A (A w)),h3,h w⟩

/-- A native algebraically closed eigenvector, restricted to ker A.
Both the commuting and anticommuting branches use the same lemma. -/
theorem eigenline_in_kernel [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (A B : Module.End K V) (hA : FourZero A)
    (hB : ∀x,A x=0→A (B x)=0) :
    ∃w : V,w≠0 ∧ A w=0 ∧ ∃lam : K,B w=lam • w := by
  let S:=LinearMap.ker A
  obtain ⟨w,hw,hAw⟩:=nonzero_kernel A hA
  have hmem : w∈S := by exact hAw
  let v : S:=⟨w,hmem⟩
  have hv : v≠0 := by
    intro hh
    apply hw
    exact congrArg Subtype.val hh
  letI : Nontrivial S := ⟨⟨v,0,hv⟩⟩
  have hS : ∀x∈S,B x∈S := by
    intro x hx
    exact hB x hx
  let E : Module.End K S:=B.restrict hS
  obtain ⟨lam,hlam⟩:=E.exists_eigenvalue
  obtain ⟨z,hz⟩:=hlam.exists_hasEigenvector
  have hz0 := (Module.End.hasEigenvector_iff.mp hz).2
  refine ⟨z.1,?_ ,z.2,lam,?_⟩
  · intro e
    apply hz0
    exact Subtype.ext e
  · exact congrArg Subtype.val hz.apply_eq_smul

theorem common_eigenline_of_injective [IsAlgClosed K] [FiniteDimensional K V]
    [Nontrivial V] (A B : Module.End K V) (a ε b1 b0 β : K)
    (hA : FourZero A) (hα : a+(2*ε-1)*β≠0) (h : Affine A B a ε b1 b0)
    (hinj : Function.Injective (quad (B+β • A) b1 b0)) :
    ∃w : V,w≠0 ∧ A w=0 ∧ ∃lam : K,B w=lam • w := by
  apply eigenline_in_kernel A B hA
  intro w hw
  rw [commute_of_injective A B a ε b1 b0 β hα h hinj,hw,map_zero]

theorem common_eigenline_of_zero_pencil [IsAlgClosed K] [FiniteDimensional K V]
    [Nontrivial V] (A B : Module.End K V) (a ε b1 b0 : K)
    (ha : a≠0) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (hA : FourZero A)
    (hz : ∀β : K,a+(2*ε-1)*β≠0→quad (B+β • A) b1 b0=0) :
    ∃w : V,w≠0 ∧ A w=0 ∧ ∃lam : K,B w=lam • w := by
  obtain ⟨b,c,hb,hc,hbc,hgb,hgc⟩:=two_generic a ε ha hTwo hThree
  have h0 : quad B b1 b0=0 := by
    simpa using hz 0 (by simpa using ha)
  have hqb := hz b hgb
  have hqc := hz c hgc
  have hanti := (zero_pencil_anticommute A B b1 b0 b c hb hc hbc
    (fun w=>by rw [h0,LinearMap.zero_apply])
    (fun w=>by rw [hqb,LinearMap.zero_apply])
    (fun w=>by rw [hqc,LinearMap.zero_apply])).2
  exact eigenline_in_kernel A B hA (anticommuting_kernel_invariant A B b1 hanti)

#print axioms two_generic
#print axioms nonzero_kernel
#print axioms eigenline_in_kernel
#print axioms common_eigenline_of_injective
#print axioms common_eigenline_of_zero_pencil
end RankFiveEigenline
