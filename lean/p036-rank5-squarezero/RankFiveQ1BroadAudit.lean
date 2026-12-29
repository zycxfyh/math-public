import RankFiveQ1DistinctPaths
import RankFiveQ1QuotientSquare
import RankFiveQ1RestrictedCoefficients
noncomputable section
namespace RankFiveQ1BroadAudit
open RankFiveAffineRelation RankFiveQ1QuotientSquare
theorem actual_quadratic_not_enough :
    quad (0:Module.End ℚ ℚ) 0 0 1=0 ∧
    cross (0:Module.End ℚ ℚ) 1 (cross (0:Module.End ℚ ℚ) 1 1)≠0 := by
  constructor <;> norm_num [quad_apply,cross_apply,smul_eq_mul]
theorem actual_zero_control :
    cross (0:Module.End ℚ ℚ) 0 (cross (0:Module.End ℚ ℚ) 0 1)=0 := by
  norm_num [cross_apply,smul_eq_mul]
#check @RankFiveQ1SpectralSquare.first_coefficients
#check @RankFiveQ1SpectralSquare.spectral_square
#check @RankFiveQ1QuotientSquare.image_cross_square
#check @RankFiveQ1QuotientSquare.two_A_image
#check @RankFiveQ1DistinctPaths.alternating_gate
#check @RankFiveQ1DistinctBlocks.diagonal_square_zero
#check @RankFiveQ1RestrictedCoefficients.repeated_forms
#print axioms RankFiveQ1SpectralSquare.first_coefficients
#print axioms RankFiveQ1SpectralSquare.spectral_square
#print axioms RankFiveQ1QuotientSquare.image_cross_square
#print axioms RankFiveQ1QuotientSquare.two_A_image
#print axioms RankFiveQ1DistinctPaths.alternating_gate
#print axioms RankFiveQ1DistinctBlocks.diagonal_square_zero
#print axioms RankFiveQ1RestrictedCoefficients.restricted_coefficients
#print axioms RankFiveQ1RestrictedCoefficients.repeated_forms
#print axioms actual_quadratic_not_enough
#print axioms actual_zero_control
end RankFiveQ1BroadAudit