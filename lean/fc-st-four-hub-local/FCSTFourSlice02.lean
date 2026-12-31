/- Split after actual check-v1 interpreter memory cap; exact slice. -/
import FCSTFourTemplates
namespace FCSTFour
theorem covered_02 : ∀ c d e f : Fin 4,
    AdjacentNE (word8 0 2 c d e f) → Covered (word8 0 2 c d e f) := by decide +kernel
end FCSTFour
