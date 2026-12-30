import IARSchurEditC0
import IARSchurEditC1
import IARSchurEditC2A
import IARSchurEditC2B
import IARSchurEditC3
import IARSchurEditC4A
import IARSchurEditC4B
import IARSchurEditC5

namespace SchurEdit
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def terminalRows0 : List Row := rowsC0
theorem cover0 : casesFor 0 selected0 ⊆ terminalRows0.map Row.req := by decide +kernel
theorem selectedGood0 : ∀ p ∈ selected0, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood0 : ∀ r ∈ terminalRows0, RowGood 545 47 eseOld 0 primary0 r := by
  exact goodC0
theorem bound0 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 0) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary0 selected0 terminalRows0 hfree hc selectedGood0 cover0 terminalGood0

def terminalRows1 : List Row := rowsC1
theorem cover1 : casesFor 1 selected1 ⊆ terminalRows1.map Row.req := by decide +kernel
theorem selectedGood1 : ∀ p ∈ selected1, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood1 : ∀ r ∈ terminalRows1, RowGood 545 47 eseOld 1 primary1 r := by
  exact goodC1
theorem bound1 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 1) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary1 selected1 terminalRows1 hfree hc selectedGood1 cover1 terminalGood1

def terminalRows2 : List Row := rowsC2A ++ rowsC2B
theorem cover2 : casesFor 2 selected2 ⊆ terminalRows2.map Row.req := by decide +kernel
theorem selectedGood2 : ∀ p ∈ selected2, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood2 : ∀ r ∈ terminalRows2, RowGood 545 47 eseOld 2 primary2 r := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact goodC2A r ha
  · exact goodC2B r hb
theorem bound2 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 2) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary2 selected2 terminalRows2 hfree hc selectedGood2 cover2 terminalGood2

def terminalRows3 : List Row := rowsC3
theorem cover3 : casesFor 3 selected3 ⊆ terminalRows3.map Row.req := by decide +kernel
theorem selectedGood3 : ∀ p ∈ selected3, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood3 : ∀ r ∈ terminalRows3, RowGood 545 47 eseOld 3 primary3 r := by
  exact goodC3
theorem bound3 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 3) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary3 selected3 terminalRows3 hfree hc selectedGood3 cover3 terminalGood3

def terminalRows4 : List Row := rowsC4A ++ rowsC4B
theorem cover4 : casesFor 4 selected4 ⊆ terminalRows4.map Row.req := by decide +kernel
theorem selectedGood4 : ∀ p ∈ selected4, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood4 : ∀ r ∈ terminalRows4, RowGood 545 47 eseOld 4 primary4 r := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact goodC4A r ha
  · exact goodC4B r hb
theorem bound4 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 4) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary4 selected4 terminalRows4 hfree hc selectedGood4 cover4 terminalGood4

def terminalRows5 : List Row := rowsC5
theorem cover5 : casesFor 5 selected5 ⊆ terminalRows5.map Row.req := by decide +kernel
theorem selectedGood5 : ∀ p ∈ selected5, 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 = 546 := by decide +kernel
theorem terminalGood5 : ∀ r ∈ terminalRows5, RowGood 545 47 eseOld 5 primary5 r := by
  exact goodC5
theorem bound5 (g : Coloring) (hfree : SchurFree 546 g) (hc : g 546 = 5) :
    47 ≤ (changed 545 eseOld g).length :=
  color_case_bound primary5 selected5 terminalRows5 hfree hc selectedGood5 cover5 terminalGood5

/-- A necessary edit count relative to one fixed 545-term published witness.
This is neither an upper bound for S(6) nor a construction of 546 terms. -/
theorem ese545_edit_lower47 (g : Coloring) (hfree : SchurFree 546 g) :
    47 ≤ (changed 545 eseOld g).length := by
  have h := (g 546).isLt
  have hs : (g 546).val = 0 ∨ (g 546).val = 1 ∨
      (g 546).val = 2 ∨ (g 546).val = 3 ∨
      (g 546).val = 4 ∨ (g 546).val = 5 := by omega
  rcases hs with h0 | h1 | h2 | h3 | h4 | h5
  · exact bound0 g hfree (Fin.ext h0)
  · exact bound1 g hfree (Fin.ext h1)
  · exact bound2 g hfree (Fin.ext h2)
  · exact bound3 g hfree (Fin.ext h3)
  · exact bound4 g hfree (Fin.ext h4)
  · exact bound5 g hfree (Fin.ext h5)

/-- The same lower bound after any injective color relabeling of the candidate. -/
theorem ese545_edit_lower47_relabel (g : Coloring) (hfree : SchurFree 546 g)
    (pi : Color → Color) (hinj : ∀ {x y}, pi x = pi y → x = y) :
    47 ≤ (changed 545 eseOld (fun x => pi (g x))).length := by
  apply ese545_edit_lower47
  intro a b ha hb hs heq
  exact hfree a b ha hb hs ⟨hinj heq.1,hinj heq.2⟩

end SchurEdit
