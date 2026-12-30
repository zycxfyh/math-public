import P045FiniteFactor
namespace P045
open Finset
open scoped BigOperators

noncomputable def sampleA (k : ℕ) : ℝ :=
  if k=3 then 5/3 else if k=4 then 4/3 else if k=5 then 11/9 else if k=6 then 10/9 else 1

theorem sampleAreas : Areas 1 sampleA := by
  constructor
  · norm_num
  · intro k hk
    by_cases h:k<7
    · interval_cases k <;> norm_num [sampleA]
    · simp [sampleA,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega]
  · intro k hk h6
    interval_cases k <;> norm_num [sampleA]
  · intro k hk
    by_cases h:k=6
    · simp [h]
    · simp [sampleA,h,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega]; norm_num
  · intro k hk
    by_cases h:k<7
    · interval_cases k <;> norm_num [sampleA]
    · simp [sampleA,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega]; norm_num
  · norm_num [sampleA]
  · norm_num [sampleA]
  · intro k hk
    by_cases h:k<7
    · interval_cases k <;> norm_num [sampleA]
    · have hh : (7:ℝ)≤k := by exact_mod_cast (show 7≤k by omega)
      simp [sampleA,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega]
      linarith

theorem sample_factor1 :
    3*(2*factor1*Real.sqrt (sampleA 6))≤
    2*Real.sqrt (sampleA 4)+4*Real.sqrt (sampleA 7) := by
  have h := all_side_pairs_factor1 1 sampleA sampleAreas (by norm_num [sampleA]) 4 7
    (by decide) (by decide) (by decide)
  norm_num at h
  linarith only [h]

example : wangRho<factor0 ∧ factor0<factor1 ∧ factor1≤1 :=
  ⟨factor0_strictly_improves_wang,by norm_num [factor0,factor1],factor1_pos.2⟩

example : ¬ halfBound factor1 (23/20) := dropped_half_cap_negative

#print axioms sampleAreas
#print axioms sample_factor1
end P045
