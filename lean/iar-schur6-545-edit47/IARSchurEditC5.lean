import IARSchurEditSeed

namespace SchurEdit
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def rowsC5Part0 : List Row := [
  ⟨[],[]⟩]
theorem goodC5Part0 : ∀ r ∈ rowsC5Part0, RowGood 545 47 eseOld 5 primary5 r := by decide +kernel

def rowsC5 : List Row := rowsC5Part0
theorem goodC5 : ∀ r ∈ rowsC5, RowGood 545 47 eseOld 5 primary5 r := by
  exact goodC5Part0

end SchurEdit
