/- Exact five-vertex colour constraints for asymmetric monochromatic cycles.
   Independent new proof; no finite enumeration of colour assignments in Lean.
   The only finite normalization is 32 chord orientation words; each closed
   branch uses an explicit directed triangle and a reversed monochromatic path.
   Original source/prior attribution in FCSSWStrictCycle. -/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

namespace FCSSWFiveChecks
def edgeFive (mask : Fin 5 → Bool) (e : Fin 10) : Fin 5 × Fin 5 :=
  if h : e.val < 5 then
    let i : Fin 5 := ⟨e.val,h⟩
    (i,i+1)
  else
    let i : Fin 5 := ⟨e.val-5,by have ht := e.isLt; omega⟩
    if mask i then (i+2,i) else (i,i+2)

def maskOf (n : Nat) (i : Fin 5) : Bool := n.testBit i.val

def Tri (m : Fin 5 → Bool) (a b c : Fin 10) : Prop :=
  (edgeFive m a).2 = (edgeFive m b).1 ∧
  (edgeFive m b).2 = (edgeFive m c).1 ∧
  (edgeFive m c).2 = (edgeFive m a).1 ∧
  (edgeFive m a).1 ≠ (edgeFive m b).1 ∧
  (edgeFive m b).1 ≠ (edgeFive m c).1 ∧
  (edgeFive m c).1 ≠ (edgeFive m a).1

def Back2 (m : Fin 5 → Bool) (a b : Fin 10) : Prop :=
  (edgeFive m a).2 = (edgeFive m b).1 ∧
  (edgeFive m b).2 + 1 = (edgeFive m a).1

def Back3 (m : Fin 5 → Bool) (a b c : Fin 10) : Prop :=
  (edgeFive m a).2 = (edgeFive m b).1 ∧
  (edgeFive m b).2 = (edgeFive m c).1 ∧
  (edgeFive m c).2 + 1 = (edgeFive m a).1

def Back4 (m : Fin 5 → Bool) (a b c d : Fin 10) : Prop :=
  (edgeFive m a).2 = (edgeFive m b).1 ∧
  (edgeFive m b).2 = (edgeFive m c).1 ∧
  (edgeFive m c).2 = (edgeFive m d).1 ∧
  (edgeFive m d).2 + 1 = (edgeFive m a).1

instance (m : Fin 5 → Bool) (a b c : Fin 10) : Decidable (Tri m a b c) := by
  unfold Tri
  infer_instance

instance (m : Fin 5 → Bool) (a b : Fin 10) : Decidable (Back2 m a b) := by
  unfold Back2
  infer_instance

instance (m : Fin 5 → Bool) (a b c : Fin 10) : Decidable (Back3 m a b c) := by
  unfold Back3
  infer_instance

instance (m : Fin 5 → Bool) (a b c d : Fin 10) : Decidable (Back4 m a b c d) := by
  unfold Back4
  infer_instance

structure FiveChecks {C : Type*} (m : Fin 5 → Bool) (f : Fin 10 → C) : Prop where
  tri : ∀ a b c, Tri m a b c → f a=f b ∨ f b=f c ∨ f a=f c
  back2 : ∀ a b, Back2 m a b → f a≠f b
  back3 : ∀ a b c, Back3 m a b c → ¬ (f a=f b ∧ f b=f c)
  back4 : ∀ a b c d, Back4 m a b c d → ¬ (f a=f b ∧ f b=f c ∧ f c=f d)

theorem mask_normalize (m : Fin 5 → Bool) :
    ∃ r : Fin 5, (∀ i, m (i+r)=maskOf 0 i) ∨
      (∀ i, m (i+r)=maskOf 1 i) ∨
      (∀ i, m (i+r)=maskOf 3 i) ∨
      (∀ i, m (i+r)=maskOf 5 i) ∨
      (∀ i, m (i+r)=maskOf 7 i) ∨
      (∀ i, m (i+r)=maskOf 11 i) ∨
      (∀ i, m (i+r)=maskOf 15 i) ∨
      (∀ i, m (i+r)=maskOf 31 i) := by
  have hh : ∀ m : Fin 5 → Bool, ∃ r : Fin 5,
      (∀ i, m (i+r)=maskOf 0 i) ∨
      (∀ i, m (i+r)=maskOf 1 i) ∨
      (∀ i, m (i+r)=maskOf 3 i) ∨
      (∀ i, m (i+r)=maskOf 5 i) ∨
      (∀ i, m (i+r)=maskOf 7 i) ∨
      (∀ i, m (i+r)=maskOf 11 i) ∨
      (∀ i, m (i+r)=maskOf 15 i) ∨
      (∀ i, m (i+r)=maskOf 31 i) := by decide
  exact hh m

variable {C : Type*} (f : Fin 10 → C)
/-- Backward chord representative 1; literal equality contradictions. -/
theorem no_mask_1 (h : FiveChecks (maskOf 1) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 0 6 8 (by decide) with e1|e1|e1
    · rcases h.tri 1 7 9 (by decide) with e2|e2|e2
      · exact h.back3 0 1 7 (by decide) ⟨e0,e2⟩
      · exact h.back2 7 9 (by decide) e2
      · exact h.back2 9 6 (by decide) (((e2.symm).trans e0.symm).trans e1)
    · exact h.back2 6 8 (by decide) e1
    · exact h.back3 8 0 1 (by decide) ⟨e1.symm,e0⟩
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 3; literal equality contradictions. -/
theorem no_mask_3 (h : FiveChecks (maskOf 3) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 1 2 6 (by decide) with e1|e1|e1
    · rcases h.tri 1 7 9 (by decide) with e2|e2|e2
      · exact h.back3 0 1 7 (by decide) ⟨e0,e2⟩
      · exact h.back2 7 9 (by decide) e2
      · exact h.back3 9 1 2 (by decide) ⟨e2.symm,e1⟩
    · exact h.back2 2 6 (by decide) e1
    · exact h.back2 6 1 (by decide) e1.symm
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 5; literal equality contradictions. -/
theorem no_mask_5 (h : FiveChecks (maskOf 5) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 0 6 8 (by decide) with e1|e1|e1
    · rcases h.tri 6 3 9 (by decide) with e2|e2|e2
      · exact h.back3 0 6 3 (by decide) ⟨e1,e2⟩
      · rcases h.tri 2 3 7 (by decide) with e3|e3|e3
        · exact h.back3 2 3 9 (by decide) ⟨e3,e2⟩
        · exact h.back2 3 7 (by decide) e3
        · exact h.back2 7 2 (by decide) e3.symm
      · exact h.back2 9 6 (by decide) e2.symm
    · exact h.back2 6 8 (by decide) e1
    · exact h.back3 8 0 1 (by decide) ⟨e1.symm,e0⟩
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 7; literal equality contradictions. -/
theorem no_mask_7 (h : FiveChecks (maskOf 7) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 1 2 6 (by decide) with e1|e1|e1
    · rcases h.tri 2 3 7 (by decide) with e2|e2|e2
      · exact h.back4 0 1 2 3 (by decide) ⟨e0,e1,e2⟩
      · exact h.back2 3 7 (by decide) e2
      · exact h.back2 7 2 (by decide) e2.symm
    · exact h.back2 2 6 (by decide) e1
    · exact h.back2 6 1 (by decide) e1.symm
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 11; literal equality contradictions. -/
theorem no_mask_11 (h : FiveChecks (maskOf 11) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 8 3 4 (by decide) with e1|e1|e1
    · exact h.back2 8 3 (by decide) e1
    · rcases h.tri 1 2 6 (by decide) with e2|e2|e2
      · rcases h.tri 1 7 9 (by decide) with e3|e3|e3
        · exact h.back3 0 1 7 (by decide) ⟨e0,e3⟩
        · exact h.back2 7 9 (by decide) e3
        · exact h.back3 9 1 2 (by decide) ⟨e3.symm,e2⟩
      · exact h.back2 2 6 (by decide) e2
      · exact h.back2 6 1 (by decide) e2.symm
    · exact h.back2 4 8 (by decide) e1.symm
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 15; literal equality contradictions. -/
theorem no_mask_15 (h : FiveChecks (maskOf 15) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 8 3 4 (by decide) with e1|e1|e1
    · exact h.back2 8 3 (by decide) e1
    · rcases h.tri 1 2 6 (by decide) with e2|e2|e2
      · rcases h.tri 2 3 7 (by decide) with e3|e3|e3
        · exact h.back4 1 2 3 4 (by decide) ⟨e2,e3,e1⟩
        · exact h.back2 3 7 (by decide) e3
        · exact h.back2 7 2 (by decide) e3.symm
      · exact h.back2 2 6 (by decide) e2
      · exact h.back2 6 1 (by decide) e2.symm
    · exact h.back2 4 8 (by decide) e1.symm
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

/-- Backward chord representative 31; literal equality contradictions. -/
theorem no_mask_31 (h : FiveChecks (maskOf 31) f) : False := by
  rcases h.tri 0 1 5 (by decide) with e0|e0|e0
  · rcases h.tri 0 9 4 (by decide) with e1|e1|e1
    · exact h.back2 0 9 (by decide) e1
    · exact h.back2 9 4 (by decide) e1
    · rcases h.tri 8 3 4 (by decide) with e2|e2|e2
      · exact h.back2 8 3 (by decide) e2
      · exact h.back4 3 4 0 1 (by decide) ⟨e2,e1.symm,e0⟩
      · exact h.back2 4 8 (by decide) e2.symm
  · exact h.back2 1 5 (by decide) e0
  · exact h.back2 5 0 (by decide) e0.symm

end FCSSWFiveChecks
