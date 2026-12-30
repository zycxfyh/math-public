/- Fresh independent root candidate for the two radical resolution modules.
No claim about multiplication, shuffle, or strict Koszul presentations. -/
import P032RadicalQuotient
open P032
namespace P032.ResolutionAudit

-- Universal statements at their actual field/coordinate interfaces.
example (K : Type*) [Field K] (e q : ℕ) :
    ExactMatrix K (splitCoeff K e q) (splitCoeff K e (e*q)) :=
  splitMatrix_exact K e q

example (K : Type*) [Field K] (c t : ℕ) :
    ExactMatrix K (augmentCoeff K c t) (splitCoeff K (c+t) c) :=
  exact_first_positive K c t

example (K : Type*) [Field K] (c t : ℕ)
    (x : Native K (c+t) 1) :
    radicalProject K c t (x 0)=0 ↔
      ∃ y : Native K (c+t) c,matrixDiff K (augmentCoeff K c t) y=x :=
  augmentation_exact K c t x

-- Nondestructive field-independent boundary examples, including empty axes.
example (K : Type*) [Field K] :
    ExactMatrix K (splitCoeff K 0 2) (splitCoeff K 0 (0*2)) :=
  splitMatrix_exact K 0 2

example (K : Type*) [Field K] :
    ExactMatrix K (augmentCoeff K 0 2) (splitCoeff K (0+2) 0) :=
  exact_first_positive K 0 2

/-- Surjectivity is not injectivity: a real nonzero discarded radical vector
lies in the kernel of the actual ring projection. -/
theorem projection_not_injective (K : Type*) [Field K] :
    ¬ Function.Injective (radicalProject K 1 1) := by
  intro h
  let x : R K (1+1) := (0,Fin.addCases (fun _=>1) (fun _=>0))
  have hx : radicalProject K 1 1 x=radicalProject K 1 1 0 := by
    apply TrivSqZeroExt.ext
    · rfl
    · funext i
      change Fin.addCases (fun _ : Fin 1 => (1:K))
        (fun _ : Fin 1 => (0:K)) (Fin.natAdd 1 i)=(0:K)
      exact Fin.addCases_right i
  have he := congrArg TrivSqZeroExt.snd (h hx)
  have he0 := congrFun he (Fin.castAdd 1 (0 : Fin 1))
  change Fin.addCases (fun _ : Fin 1 => (1:K))
    (fun _ : Fin 1 => (0:K)) (Fin.castAdd 1 (0:Fin 1))=(0:K) at he0
  have h10 : (1:K)=0 := by rw [Fin.addCases_left] at he0; exact he0
  exact one_ne_zero h10

#print axioms splitMatrix_exact
#print axioms splitMatrix_square_zero
#print axioms radicalProject_surjective
#print axioms augmentation_exact
#print axioms exact_first_positive
#print axioms projection_not_injective
end P032.ResolutionAudit
