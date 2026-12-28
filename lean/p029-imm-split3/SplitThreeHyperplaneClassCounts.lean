/- Genuine marked fixed-ring isomorphism classes over the two canonical
   (2,2) hyperplanes. No coded census; class counts use native stabilizers. -/
import SplitThreeHyperplaneStabilizers
import SplitThreeNativeHyperplaneDraft
set_option autoImplicit false
namespace P029.HyperplaneClassCounts
open P029.NativeCriterion P029.NativeHyperplanes P029.SplitRing
open P029.FixedRingIso P029.MarkingOrbits P029.FixedMarkingCount P029.HyperplaneStabilizers
variable {k : Type*} [Field k]

def upperRho : H k →ₗ[k] M2 k where
  toFun z := !![z 0,z 1;0,z 2]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' a x := by ext i j; fin_cases i <;> fin_cases j <;> simp

def traceRho : H k →ₗ[k] M2 k where
  toFun z := !![z 0,z 1;z 2,-z 0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' a x := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem upper_rho_injective : Function.Injective (upperRho : H k →ₗ[k] M2 k) := by
  intro a b he
  funext i
  fin_cases i
  · exact congrFun (congrFun he 0) 0
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 1) 1

theorem trace_rho_injective : Function.Injective (traceRho : H k →ₗ[k] M2 k) := by
  intro a b he
  funext i
  fin_cases i
  · exact congrFun (congrFun he 0) 0
  · exact congrFun (congrFun he 0) 1
  · exact congrFun (congrFun he 1) 0

theorem upper_rho_range :
    Set.range (upperRho : H k →ₗ[k] M2 k)=(↑(upperT : Submodule k (M2 k)) : Set (M2 k)) := by
  ext h
  constructor
  · rintro ⟨a,rfl⟩; rfl
  · intro hh
    refine ⟨![h 0 0,h 0 1,h 1 1],?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact hh.symm
    · rfl

theorem trace_rho_range :
    Set.range (traceRho : H k →ₗ[k] M2 k)=(↑(traceT : Submodule k (M2 k)) : Set (M2 k)) := by
  ext h
  constructor
  · rintro ⟨a,rfl⟩
    change a 0+(-a 0)=0
    simp
  · intro hh
    refine ⟨![h 0 0,h 0 1,h 1 0],?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · change -h 0 0=h 1 1
      change h 0 0+h 1 1=0 at hh
      linear_combination -hh

def upperMark : Markings (upperT : Submodule k (M2 k)) :=
  ⟨upperRho,upper_rho_injective,upper_rho_range⟩
def traceMark : Markings (traceT : Submodule k (M2 k)) :=
  ⟨traceRho,trace_rho_injective,trace_rho_range⟩

theorem upper_dim : Module.finrank k (upperT : Submodule k (M2 k))=3 := by
  have h : (upperRho : H k →ₗ[k] M2 k).range=upperT := SetLike.coe_injective upper_rho_range
  rw [← h,LinearMap.finrank_range_of_inj upper_rho_injective]
  simp [H]

theorem trace_dim : Module.finrank k (traceT : Submodule k (M2 k))=3 := by
  have h : (traceRho : H k →ₗ[k] M2 k).range=traceT := SetLike.coe_injective trace_rho_range
  rw [← h,LinearMap.finrank_range_of_inj trace_rho_injective]
  simp [H]

theorem upper_binary_class_count :
    Nat.card (FixedClasses (upperT : Submodule (ZMod 2) (M2 (ZMod 2))))=42 := by
  have hS : Nat.card (SpaceStab (upperT : Submodule (ZMod 2) (M2 (ZMod 2))))=4 := by
    rw [upper_stabilizer_card,Nat.card_units]
    norm_num [Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨hK,hL⟩ := hyperplane_good (upperT : Submodule (ZMod 2) (M2 (ZMod 2))) upper_dim
  exact binary_classes_of_native_stabilizer upperT upperMark hL hK 4 (by decide) hS

theorem trace_binary_class_count :
    Nat.card (FixedClasses (traceT : Submodule (ZMod 2) (M2 (ZMod 2))))=28 := by
  have hS : Nat.card (SpaceStab (traceT : Submodule (ZMod 2) (M2 (ZMod 2))))=6 := by
    rw [trace_stabilizer_card,Matrix.card_GL_field,Nat.card_units]
    norm_num [Nat.card_eq_fintype_card,ZMod.card,Fin.prod_univ_succ]
  obtain ⟨hK,hL⟩ := hyperplane_good (traceT : Submodule (ZMod 2) (M2 (ZMod 2))) trace_dim
  exact binary_classes_of_native_stabilizer traceT traceMark hL hK 6 (by decide) hS

#print axioms upper_dim
#print axioms trace_dim
#print axioms upper_binary_class_count
#print axioms trace_binary_class_count
end P029.HyperplaneClassCounts
