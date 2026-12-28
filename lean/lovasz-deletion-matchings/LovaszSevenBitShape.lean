import LovaszFourGenericHierarchy
namespace LovaszMin.SevenResidual
def root (i : Fin 4) : Fin 7 := Fin.castLE (by decide) i
def other (i : Fin 3) : Fin 7 := ⟨i.val+4,by omega⟩
def marks (i : Fin 4) : Option (Fin 7) := some (root i)

def rrBit (r : Fin 64) (i : Fin 6) : Bool := r.val.testBit i.val
def rowBit (r : Fin 8) (i : Fin 3) : Bool := r.val.testBit i.val

theorem rr_complete : ∀ f : Fin 6→Bool, ∃ r : Fin 64,∀ i,rrBit r i=f i := by decide +kernel
theorem row_complete : ∀ f : Fin 3→Bool, ∃ r : Fin 8,∀ i,rowBit r i=f i := by decide +kernel


#print axioms rr_complete
#print axioms row_complete
end LovaszMin.SevenResidual
