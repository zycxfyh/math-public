/- Intentional false migration control; not a result. Never merge. -/
import Height3Controls
open NCIHeight3.Poset NCIHeight3.Poset.Controls
set_option autoImplicit false
example : canonicalMu zeroBottomDiamond 0 = 1 := by decide
