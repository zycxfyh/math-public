/-
Independent literal controls for the new homogeneous word and residue
quotient machinery. These are not a second proof of the prior Taylor
obstruction.
-/
module
public import P032StrictRational

@[expose] public section
namespace P032Taylor

example : wordDegree (fun _ : Fin 1 => (0:ℕ))
    (Additive.ofMul (FreeMonoid.of (0 : Fin 1)))=0 := rfl
example : wordDegree (fun _ : Fin 1 => (2:ℕ))
    (Additive.ofMul (FreeMonoid.of (0 : Fin 1)))=2 := rfl
example : (FreeMonoid.of (0 : Fin 1)).length=1 := rfl

end P032Taylor
