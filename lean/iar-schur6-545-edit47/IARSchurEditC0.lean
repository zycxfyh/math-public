import IARSchurEditSeed

namespace SchurEdit
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def rowsC0Part0 : List Row := [
  ⟨[],[]⟩]
theorem goodC0Part0 : ∀ r ∈ rowsC0Part0, RowGood 545 47 eseOld 0 primary0 r := by decide +kernel

def rowsC0 : List Row := rowsC0Part0
theorem goodC0 : ∀ r ∈ rowsC0, RowGood 545 47 eseOld 0 primary0 r := by
  exact goodC0Part0

end SchurEdit
