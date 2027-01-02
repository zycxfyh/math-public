import ConnectedSixLocal
import Mathlib.Logic.Equiv.Basic

namespace ConnectedSix

abbrev LeftIdx (i : Fin 3) := Fin (lw (decide (i=0)))
abbrev RightIdx (i : Fin 3) := Fin (rw (decide (i=0)))

def leftIndexMap (j : Fin 6) : Σ i : Fin 3, LeftIdx i :=
  ![⟨1,⟨0,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩,⟨0,⟨0,by decide⟩⟩,⟨0,⟨1,by decide⟩⟩,⟨0,⟨2,by decide⟩⟩,⟨0,⟨3,by decide⟩⟩] j

def rightIndexMap (p : Bool × Fin 6) : Σ i : Fin 3, RightIdx i :=
  if p.1 then ⟨0, p.2⟩ else
    ![⟨1,⟨0,by decide⟩⟩,⟨1,⟨1,by decide⟩⟩,⟨1,⟨2,by decide⟩⟩,⟨2,⟨2,by decide⟩⟩,⟨2,⟨1,by decide⟩⟩,⟨2,⟨0,by decide⟩⟩] p.2

theorem leftIndexMap_bij : Function.Bijective leftIndexMap := by
  decide

theorem rightIndexMap_bij : Function.Bijective rightIndexMap := by
  decide

noncomputable def leftIndex : Fin 6 ≃ Σ i : Fin 3, LeftIdx i :=
  Equiv.ofBijective leftIndexMap leftIndexMap_bij
noncomputable def rightIndex : (Bool × Fin 6) ≃ Σ i : Fin 3, RightIdx i :=
  Equiv.ofBijective rightIndexMap rightIndexMap_bij

universe u
variable {A B E : Type u}
variable (L : A × Fin 3 ≃ E) (R : B × Fin 3 ≃ E)

/-- Slot zero in the two incidence enumerations belongs to the same perfect matching. -/
def mark (e : E) : Bool := decide ((L.symm e).2 = 0)
def Aligned : Prop := ∀ e : E, (L.symm e).2=0 ↔ (R.symm e).2=0

theorem mark_L (a : A) (i : Fin 3) :
    mark L (L (a,i)) = decide (i=0) := by simp [mark]

theorem mark_R (h : Aligned L R) (b : B) (i : Fin 3) :
    mark L (R (b,i)) = decide (i=0) := by
  unfold mark
  have := h (R (b,i))
  simp at this
  simp [this]

abbrev LPorts := Σ e : E, Fin (lw (mark L e))
abbrev RPorts := Σ e : E, Fin (rw (mark L e))
abbrev IParts := Σ e : E, Fin (iw (mark L e))
abbrev IPorts := Σ e : E, Fin (iw (mark L e)) × Fin 6
abbrev Parts := A ⊕ ((B × Bool) ⊕ IParts L)

/-- Re-index the six slots at a left vertex by its three distinct incident edge ports. -/
noncomputable def leftPorts : (A × Fin 6) ≃ LPorts L :=
  (Equiv.sigmaEquivProd A (Fin 6)).symm |>.trans
    (Equiv.sigmaCongrRight (fun _ => leftIndex)) |>.trans
    (Equiv.sigmaAssocProd).symm |>.trans
    (Equiv.sigmaCongrRight (fun x => Equiv.cast (by rw [mark_L]))) |>.trans
    (Equiv.sigmaCongrLeft L)

/-- Re-index the two six-edge groups at a right vertex by its incident edge ports. -/
noncomputable def rightPorts (h : Aligned L R) : ((B × Bool) × Fin 6) ≃ RPorts L :=
  (Equiv.prodAssoc B Bool (Fin 6)).trans
    ((Equiv.sigmaEquivProd B (Bool × Fin 6)).symm) |>.trans
    (Equiv.sigmaCongrRight (fun _ => rightIndex)) |>.trans
    (Equiv.sigmaAssocProd).symm |>.trans
    (Equiv.sigmaCongrRight (fun x => Equiv.cast (by rw [mark_R L R h]))) |>.trans
    (Equiv.sigmaCongrLeft R)

noncomputable def grouping (h : Aligned L R) : (Parts L (B:=B) × Fin 6) ≃ (E × Fin 22) :=
  (Equiv.sumProdDistrib _ _ _).trans
    (Equiv.sumCongr (leftPorts L) ((Equiv.sumProdDistrib _ _ _).trans
      (Equiv.sumCongr (rightPorts L R h) (Equiv.sigmaProdDistrib _ _)))) |>.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaSumDistrib _ _).symm) |>.trans
    (Equiv.sigmaSumDistrib _ _).symm |>.trans
    (Equiv.sigmaCongrRight (fun e => localEquiv (mark L e))) |>.trans
    (Equiv.sigmaEquivProd E (Fin 22))

-- #print axioms leftIndexMap_bij
-- #print axioms rightIndexMap_bij
-- #print axioms grouping
end ConnectedSix
