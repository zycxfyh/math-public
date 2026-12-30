import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ext
namespace P037Orbit
variable {K : Type*} [CommRing K]
@[ext] structure Obs (K : Type*) where
  a : K
  b : K
  c : K
  u : K
  v : K
  w : K
  z : K

def step (x : Obs K) : Obs K :=
  let D := x.b*x.v-x.c*x.u
  let G := -x.a*x.z-x.b*x.w
  ⟨x.u,x.v+x.w,x.z,x.b*D,x.c*D,-x.a*G,x.b*G⟩

def scale (k l : K) (x : Obs K) : Obs K :=
  ⟨k*x.a,k*x.b,k*x.c,l*x.u,l*x.v,l*x.w,l*x.z⟩
def initial (r s : K) : Obs K := ⟨-r,1,r,0,1,s,0⟩
def zeroObs : Obs K := ⟨0,0,0,0,0,0,0⟩
theorem step_scale (k l : K) (x : Obs K) :
  step (scale k l x) = scale l (k^2*l) (step x) := by
  ext <;> simp [step,scale] <;> ring
theorem step_neg_one (r : K) :
    step (initial r (-1)) = ⟨0,0,0,1,r,r,1⟩ := by
  ext <;> simp [step,initial] <;> ring
theorem step_neg_one_two (r : K) :
    step (step (initial r (-1))) = ⟨1,2*r,1,0,0,0,0⟩ := by
  rw [step_neg_one]
  ext <;> simp [step] <;> ring
theorem step_one_four (r : K) :
    step (step (step (step (initial r 1)))) = zeroObs := by
  ext <;> simp [step,initial,zeroObs] <;> ring
/-- Polynomial four-step recurrence, before dividing by s². -/
theorem regular_four_polynomial (r s : K) :
    step (step (step (step (initial r s)))) =
      scale ((1+s)^2*r*s*(1-s)) (-(1+s)^6*r^4*s*(1-s))
        ⟨r,1,-r,0,s^2,1,0⟩ := by
  ext <;> simp [step,initial,scale] <;> ring
end P037Orbit
