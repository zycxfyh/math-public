/- Exact fixed-ring counts in the three stable middle families. -/
import SplitThreeTwoTwoClassification
set_option autoImplicit false
namespace P029.FieldExtension
open P029.NativeCriterion P029.NativeHyperplanes P029.NativeNormalForms P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
open P029.HyperplaneClassCounts P029.HyperplaneExhaustive P029.ThreeTwoClassification
open P029.DependentStab P029.DependentCount P029.ExhaustiveNormalForms P029.ActualCases
variable {k : Type*} [Field k]

abbrev Tri (k : Type*) [Field k] := (upperT : Submodule k (M2 k))
abbrev Tr (k : Type*) [Field k] := (traceT : Submodule k (M2 k))
abbrev Dep (k : Type*) [Field k] := (depT : Submodule k (M23 k))

theorem triLine (w : W k) (hw : w ≠ 0) : LineRealized (↑(Tri k) : Set (Rect k 2)) w :=
  hyperplane_line_realized (Tri k) upper_dim w hw
theorem triKer : CommonKernelZero (↑(Tri k) : Set (Rect k 2)) :=
  hyperplane_common_kernel_zero (Tri k) upper_dim
theorem trLine (w : W k) (hw : w ≠ 0) : LineRealized (↑(Tr k) : Set (Rect k 2)) w :=
  hyperplane_line_realized (Tr k) trace_dim w hw
theorem trKer : CommonKernelZero (↑(Tr k) : Set (Rect k 2)) :=
  hyperplane_common_kernel_zero (Tr k) trace_dim

def depMark : Markings (Dep k) :=
  ⟨dependentRho,dependentRho_injective,rfl⟩
theorem depLine (w : W k) (_ : w ≠ 0) : LineRealized (↑(Dep k) : Set (Rect k 3)) w := by
  change LineRealized (Set.range (dependentRho : Mark k 3)) w
  rw [dependentRho_range]
  exact dependent_realizes_all w
theorem depKer : CommonKernelZero (↑(Dep k) : Set (Rect k 3)) := by
  change CommonKernelZero (Set.range (dependentRho : Mark k 3))
  rw [dependentRho_range]
  exact dependent_common_kernel_zero

def planeCount (q : ℕ) := q^2 + q + 1
def glTwo (q : ℕ) := (q^2-1)*(q^2-q)
def glThree (q : ℕ) := (q^3-1)*((q^3-q)*(q^3-q^2))

/-- Use q = 2 + n to factor the truncated differences in natural numbers. -/
theorem orbitArithmetic (q : ℕ) (hq : 2 ≤ q) :
    (0 < q^2*(q-1)^4 ∧ 0 < glTwo q*(q-1) ∧ 0 < glTwo q*(q-1)^2*q^2) ∧
    glThree q*(q-1) = planeCount q*(planeCount q-1)*(q^2*(q-1)^4) ∧
    glThree q*(q-1) = q^2*(q^3-1)*(glTwo q*(q-1)) ∧
    glThree q*(q-1) = planeCount q*(glTwo q*(q-1)^2*q^2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hq
  let x := 2+n
  have a : x-1 = 1+n := by unfold x; omega
  have b : x^2-1 = (1+n)*(x+1) := by apply Nat.sub_eq_of_eq_add; unfold x; ring
  have c : x^2-x = (1+n)*x := by apply Nat.sub_eq_of_eq_add; unfold x; ring
  have d : x^3-1 = (1+n)*(x^2+x+1) := by apply Nat.sub_eq_of_eq_add; unfold x; ring
  have e : x^3-x = (1+n)*(x+1)*x := by apply Nat.sub_eq_of_eq_add; unfold x; ring
  have f : x^3-x^2 = (1+n)*x^2 := by apply Nat.sub_eq_of_eq_add; unfold x; ring
  unfold glTwo glThree planeCount
  rw [a,b,c,d,e,f,Nat.add_sub_cancel]
  unfold x
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  all_goals first | positivity | ring

variable [Fintype k]

theorem triCount : Nat.card (FixedClasses (Tri k)) =
    planeCount (Fintype.card k)*(planeCount (Fintype.card k)-1) := by
  have he := marking_class_card_formula (Tri k) upperMark triLine triKer
  rw [upper_stabilizer_card,Nat.card_units,Nat.card_eq_fintype_card (α:=k)] at he
  obtain ⟨hp,eqn,_⟩ := orbitArithmetic (Fintype.card k) Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right hp.1
  rw [← he,← eqn]
  simp [glThree,Fin.prod_univ_succ]

theorem trCount : Nat.card (FixedClasses (Tr k)) =
    (Fintype.card k)^2*((Fintype.card k)^3-1) := by
  have he := marking_class_card_formula (Tr k) traceMark trLine trKer
  rw [trace_stabilizer_card,Matrix.card_GL_field,Nat.card_units,Nat.card_eq_fintype_card (α:=k)] at he
  obtain ⟨hp,_,eqn,_⟩ := orbitArithmetic (Fintype.card k) Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right hp.2.1
  rw [← eqn]
  simpa [glThree,glTwo,Fin.prod_univ_succ] using he.symm

theorem depCount : Nat.card (FixedClasses (Dep k)) = planeCount (Fintype.card k) := by
  have he := marking_class_card_formula (Dep k) depMark depLine depKer
  rw [dependent_stabilizer_card,Matrix.card_GL_field,Nat.card_units,Nat.card_eq_fintype_card (α:=k)] at he
  obtain ⟨hp,_,_,eqn⟩ := orbitArithmetic (Fintype.card k) Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right hp.2.2
  rw [← eqn]
  simpa [glThree,glTwo,Fin.prod_univ_succ] using he.symm

#print axioms triCount
#print axioms trCount
#print axioms depCount
end P029.FieldExtension
