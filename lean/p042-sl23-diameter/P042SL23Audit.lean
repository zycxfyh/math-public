/- Independent consumer / controls, NOT compiled. -/
import P042SL23Terminal
namespace SL23Research
theorem symmetric_non_generator : Symmetric (pairSet (enumerated 2) (enumerated 2)) := by
  unfold Symmetric
  decide +kernel
theorem omitted_generator_fails :
    ball (pairSet (enumerated 2) (enumerated 2)) 4 ≠ Finset.univ := by
  intro h
  exact idx_missing 2 2 15 4 (by decide +kernel) (by rw [h]; simp)
theorem exact_witness_anti_vacuity : negIdentity ∉ ball extremal 3 ∧ negIdentity ∈ ball extremal 4 := by
  refine ⟨extremal_neg_missing,?_⟩
  rw [extremal_ball_four]
  simp
#check worst_symmetric_diameter_exact
#print axioms mem_ball_word
#print axioms word_mem_ball
#print axioms generates_of_closure
#print axioms closure_of_generates
#print axioms pair_good
#print axioms generating_pair_radius_four
#print axioms worst_symmetric_diameter_exact
#print axioms symmetric_non_generator
#print axioms omitted_generator_fails
#print axioms exact_witness_anti_vacuity
end SL23Research

