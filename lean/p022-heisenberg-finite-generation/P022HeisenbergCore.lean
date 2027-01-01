import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace P022
/-- Coordinates of the upper unitriangular 3×3 group.  The literal group law
is the polynomial matrix product from Alvir et al. arXiv:2006.11805v2. -/
@[ext] structure Heisenberg (K : Type*) where
  a : K
  b : K
  c : K

namespace Heisenberg
variable {K : Type*} [CommRing K]
instance : One (Heisenberg K) := ⟨⟨0,0,0⟩⟩
instance : Mul (Heisenberg K) := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c+x.a*y.b⟩⟩
instance : Inv (Heisenberg K) := ⟨fun x=>⟨-x.a,-x.b,-x.c+x.a*x.b⟩⟩

@[simp] theorem one_a : (1:Heisenberg K).a=0 := rfl
@[simp] theorem one_b : (1:Heisenberg K).b=0 := rfl
@[simp] theorem one_c : (1:Heisenberg K).c=0 := rfl
@[simp] theorem mul_a (x y : Heisenberg K) : (x*y).a=x.a+y.a := rfl
@[simp] theorem mul_b (x y : Heisenberg K) : (x*y).b=x.b+y.b := rfl
@[simp] theorem mul_c (x y : Heisenberg K) : (x*y).c=x.c+y.c+x.a*y.b := rfl
@[simp] theorem inv_a (x : Heisenberg K) : (x⁻¹).a=-x.a := rfl
@[simp] theorem inv_b (x : Heisenberg K) : (x⁻¹).b=-x.b := rfl
@[simp] theorem inv_c (x : Heisenberg K) : (x⁻¹).c=-x.c+x.a*x.b := rfl

instance : Group (Heisenberg K) :=
  Group.ofLeftAxioms (fun x y z => by ext <;> simp <;> ring)
    (fun x=>by ext <;> simp)
    (fun x=>by ext <;> simp <;> ring)

def central (z : K) : Heisenberg K := ⟨0,0,z⟩
def det (x y : Heisenberg K) : K := x.a*y.b-y.a*x.b
def comm (x y : Heisenberg K) : Heisenberg K := x*y*x⁻¹*y⁻¹

theorem central_injective : Function.Injective (central : K→Heisenberg K) :=
  fun _ _ h => congrArg Heisenberg.c h
theorem central_zero : central (0:K)=1 := rfl
theorem central_add (x y : K) : central (x+y)=central x*central y := by
  ext <;> simp [central]
theorem comm_formula (x y : Heisenberg K) : comm x y=central (det x y) := by
  ext <;> simp [comm,central,det] <;> ring

theorem center_coordinates (x : Heisenberg K) :
    (∀ y, comm x y=1) ↔ x.a=0 ∧ x.b=0 := by
  constructor
  · intro h
    have h1 := congrArg Heisenberg.c (h ⟨0,1,0⟩)
    have h2 := congrArg Heisenberg.c (h ⟨1,0,0⟩)
    rw [comm_formula] at h1 h2
    simp [central,det] at h1 h2
    exact ⟨h1,h2⟩
  · rintro ⟨ha,hb⟩ y
    rw [comm_formula,show det x y=0 by simp [det,ha,hb],central_zero]

/-- All commutators are central, in the literal group law. -/
theorem class_two (x y z : Heisenberg K) : comm (comm x y) z=1 := by
  rw [comm_formula x y]
  exact (center_coordinates _).mpr (by simp [central]) z
end Heisenberg
end P022
