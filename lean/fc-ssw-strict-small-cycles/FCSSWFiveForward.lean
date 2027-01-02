/- All-forward orientation: the five chord colours are pairwise distinct.
   Uses only concrete index identities and the local equality constraints. -/
import FCSSWFiveChecks

namespace FCSSWFiveChecks

def aIdx (i : Fin 5) : Fin 10 := ⟨i.val,by have ht := i.isLt; omega⟩
def bIdx (i : Fin 5) : Fin 10 := ⟨i.val+5,by have ht := i.isLt; omega⟩

theorem forward_five_colours {C : Type*} (f : Fin 10 → C)
    (h : FiveChecks (maskOf 0) f) : Function.Injective (fun i => f (bIdx i)) := by
  let a : Fin 5 → C := fun i => f (aIdx i)
  let b : Fin 5 → C := fun i => f (bIdx i)
  have tabTri : ∀ i : Fin 5, Tri (maskOf 0) (aIdx i) (bIdx (i+1)) (bIdx (i+3)) := by decide
  have tab2 : ∀ i : Fin 5, Back2 (maskOf 0) (bIdx i) (bIdx (i+2)) := by decide
  have hb2 : ∀ i : Fin 5, b i≠b (i+2) :=
    fun i => h.back2 _ _ (tab2 i)
  have tabShift : ∀ i : Fin 5, (i+1)+2=i+3 := by decide
  have hchoice : ∀ i : Fin 5, a i=b (i+1) ∨ a i=b (i+3) := by
    intro i
    rcases h.tri _ _ _ (tabTri i) with h1|h2|h3
    · exact Or.inl h1
    · have he : b (i+1)=b (i+3) := h2
      exact False.elim (hb2 (i+1) (he.trans (congrArg b (tabShift i).symm)))
    · exact Or.inr h3
  have tab121 : ∀ i : Fin 5,
      Back3 (maskOf 0) (aIdx i) (bIdx (i+1)) (aIdx (i+3)) := by decide
  have tab33 : ∀ i : Fin 5, (i+3)+3=i+1 := by decide
  have propagate : ∀ i : Fin 5, a i=b (i+1) → a (i+3)=b ((i+3)+1) := by
    intro i hi
    rcases hchoice (i+3) with hL|hR
    · exact hL
    · have hr : a (i+3)=b (i+1) := hR.trans (congrArg b (tab33 i))
      exact False.elim (h.back3 _ _ _ (tab121 i) ⟨hi,hr.symm⟩)
  have hb1 : ∀ i : Fin 5, b i≠b (i+1) := by
    by_cases hex : ∃ i : Fin 5, a i=b (i+1)
    · obtain ⟨r,hr⟩ := hex
      have h1 := propagate r hr
      have h2 := propagate (r+3) h1
      have h3 := propagate ((r+3)+3) h2
      have h4 := propagate (((r+3)+3)+3) h3
      have cover : ∀ r i : Fin 5, i=r ∨ i=r+3 ∨ i=(r+3)+3 ∨
          i=((r+3)+3)+3 ∨ i=(((r+3)+3)+3)+3 := by decide
      have hAll : ∀ i : Fin 5, a i=b (i+1) := by
        intro i
        rcases cover r i with e|e|e|e|e
        · rw [e]; exact hr
        · rw [e]; exact h1
        · rw [e]; exact h2
        · rw [e]; exact h3
        · rw [e]; exact h4
      have tab112 : ∀ i : Fin 5,
          Back3 (maskOf 0) (aIdx i) (aIdx (i+1)) (bIdx ((i+1)+1)) := by decide
      have hstep : ∀ i : Fin 5, b (i+1)≠b ((i+1)+1) := by
        intro i he
        exact h.back3 _ _ _ (tab112 i)
          ⟨(hAll i).trans (he.trans (hAll (i+1)).symm),hAll (i+1)⟩
      have tab41 : ∀ i : Fin 5, (i+4)+1=i := by decide
      intro i hi
      have he := hstep (i+4)
      rw [tab41 i] at he
      exact he hi
    · have hAll : ∀ i : Fin 5, a i=b (i+3) := by
        intro i
        rcases hchoice i with hL|hR
        · exact False.elim (hex ⟨i,hL⟩)
        · exact hR
      have tab211 : ∀ i : Fin 5,
          Back3 (maskOf 0) (bIdx i) (aIdx (i+2)) (aIdx (i+3)) := by decide
      have tab23 : ∀ i : Fin 5, (i+2)+3=i := by decide
      intro i hi
      have h2 : a (i+2)=b i := (hAll (i+2)).trans (congrArg b (tab23 i))
      have h3 : a (i+3)=b (i+1) := (hAll (i+3)).trans (congrArg b (tab33 i))
      exact h.back3 _ _ _ (tab211 i) ⟨h2.symm,h2.trans (hi.trans h3.symm)⟩
  have pair : ∀ i j : Fin 5, i=j ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 ∨ i=j+2 := by decide
  intro i j he
  change b i=b j at he
  rcases pair i j with hij|h1|h2|h3|h4
  · exact hij
  · rw [h1] at he
    exact False.elim (hb1 i he)
  · rw [h2] at he
    exact False.elim (hb2 i he)
  · rw [h3] at he
    exact False.elim (hb1 j he.symm)
  · rw [h4] at he
    exact False.elim (hb2 j he.symm)

end FCSSWFiveChecks
