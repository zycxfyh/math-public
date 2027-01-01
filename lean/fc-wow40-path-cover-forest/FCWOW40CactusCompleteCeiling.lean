/- Exact original real-ceiling statement on conventional cactus graphs.
   Uses only the accepted Nat result and earlier native cast adapter. -/
import FCWOW40CactusCompleteNat
import FCWOW40AmbientCeiling

namespace FCWOW40CactusComplete
open SimpleGraph FCWOW40Ambient FCWOW40CactusFundamental
variable {V : Type*} [DecidableEq V] [Fintype V] [Nontrivial V] {G : SimpleGraph V}

theorem cactus_original_ceiling (hG : G.Connected) (hc : CactusLiteral G) :
    ⌈(((pathCoverNumber G : ℝ)+(bipSize G : ℝ)+1)/2)⌉ ≤ (forestSize G : ℤ) :=
  literal_ceil_of_nat _ _ _ (cactus_original_nat hG hc)

end FCWOW40CactusComplete
