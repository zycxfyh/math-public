import RankFiveHalfRootRankOneR
import RankFiveHalfRootRSquare
import RankFiveHalfRootCoefficients

/-! UNCOMPILED. Exhaustive common annihilator for the native reduced
pencil, once its full linear span is known to consist of nilpotent maps.
The span condition is a remaining analytic proof obligation, not an
assumption permitted in the eventual original train-algebra theorem. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem common_kernel_of_nilpotent_reduced_pencil (Z P R : Module.End K W)
    (hd : Module.finrank K W=4)
    (hnil : ∀ t a b : K,(t • Z+a • P+b • R)^4=0)
    (hred : ∀ a b : K,let H := Z+a • P+b • R
      H*H*(P+(2*a) • R)+H*R=0) :
    ∃ w : W,w≠0 ∧ Z w=0 ∧ P w=0 ∧ R w=0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    reduced_pencil_coefficients Z P R hred
  have hZ4 : Z^4=0 := by simpa using hnil 1 0 0
  have hP4 : P^4=0 := by simpa using hnil 0 1 0
  have hR3 : R^3=0 := by simpa [pow_succ] using h₈
  have hRle := rank_le_two_cube_zero R (by omega : Module.finrank K W≤4) hR3
  by_cases hz : R=0
  · have hP3 : P^3=0 := by simpa [hz,pow_succ] using h₃
    have hrel : Z*P*P+P*Z*P=0 := by simpa [hz,add_mul] using h₁
    have hPencil (t : K) : (Z+t • P)^4=0 := by simpa using hnil 1 t 0
    obtain ⟨w,hw,hwz,hwp⟩ := common_kernel_R_zero_of_pencil Z P
      (by omega) (by omega) hZ4 hP3 hrel hPencil
    exact ⟨w,hw,hwz,hwp,by simp [hz]⟩
  have hRpos := rank_pos_of_ne_zero R hz
  by_cases hrank : imageRank R=1
  · exact common_kernel_R_rank_one Z P R hd hrank hnil h₀ h₁ h₂ h₃ h₄
  have hRank2 : imageRank R=2 := by omega
  by_cases hR2 : R*R=0
  · have hRPR : R*P*R=0 := by simpa [hR2] using h₇
    have hb : (Z*R+R*Z)*P=0 := by simpa [hR2] using h₂
    have hZP : (Z+P)^4=0 := by simpa using hnil 1 1 0
    exact common_kernel_R_square_zero_rank_two Z P R
      (by omega) hRank2 hZ4 hP4 hZP hR2 hRPR hb h₄
  · exact common_kernel_R_square_ne_zero Z P R (by omega)
      hZ4 hP4 hR3 hR2 h₇ h₆ h₅ h₄

theorem common_kernel_of_nilpotent_full_pencil (Z P R : Module.End K W)
    (hd : Module.finrank K W=4)
    (hnil : ∀ t a b : K,(t • Z+a • P+b • R)^4=0)
    (h : ∀ a b : K,let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0) :
    ∃ w : W,w≠0 ∧ Z w=0 ∧ P w=0 ∧ R w=0 :=
  common_kernel_of_nilpotent_reduced_pencil Z P R hd hnil
    (pencil_reduced Z P R h (fun a b=>by simpa using hnil 1 a b))

-- #print axioms common_kernel_of_nilpotent_reduced_pencil
-- #print axioms common_kernel_of_nilpotent_full_pencil
end RankFiveHalfRoot
