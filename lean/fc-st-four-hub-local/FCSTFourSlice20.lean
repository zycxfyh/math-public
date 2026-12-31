/- Split after actual check-v1 interpreter memory cap; exact slice. -/
import FCSTFourTemplates
namespace FCSTFour
theorem covered_20 : ∀ c d e f : Fin 4,
    AdjacentNE (word8 2 0 c d e f) → Covered (word8 2 0 c d e f) := by decide +kernel
end FCSTFour
