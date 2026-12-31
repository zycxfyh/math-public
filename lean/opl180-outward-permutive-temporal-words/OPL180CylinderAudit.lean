/- Static independent controls: actual overlapping spatial support and a
   finite shared-bit initial law that has fair marginals but not product law. -/
import OPL180CylinderOriginal

namespace OPL180CylinderAudit
open OPL180 OPL180Prob Finset

/-- Nine syntactic length-two paths in a width-three window reach only five
    distinct initial coordinates. -/
theorem support_deduplicates : (runSupport 2 1 2 0).card = 5 := by decide

theorem empty_word_support : wordSupport 2 0 1 0 0 = ∅ := by decide

def sharedConfig (b : Bool) : Config := fun _ => b

def sharedFalseCount (t : Nat) : Nat :=
  ((univ : Finset Bool).filter fun b =>
    run (rightCopy 0) 1 t (sharedConfig b) 0 = false).card

def sharedTwoFalseCount : Nat :=
  ((univ : Finset Bool).filter fun b =>
    run (rightCopy 0) 1 0 (sharedConfig b) 0 = false ∧
    run (rightCopy 0) 1 1 (sharedConfig b) 0 = false).card

/-- Uniform sampling of the two shared-bit configurations: each time
    has false probability 1/2, but their joint false probability is 1/2,
    not 1/4. These are exact finite counts, not a constructed Measure. -/
theorem shared_bit_marginal_control :
    sharedFalseCount 0 = 1 ∧ sharedFalseCount 1 = 1 := by decide

theorem shared_bit_joint_control : sharedTwoFalseCount = 1 := by decide

theorem shared_bit_violates_product_bound :
    (univ : Finset Bool).card < 4 * sharedTwoFalseCount := by decide

#print axioms OPL180.run_congr_support
#print axioms OPL180.run_support_mem_word
#print axioms OPL180.word_congr_support
#print axioms OPL180.mem_pivotSet_iff
#print axioms OPL180.outside_not_pivot
#print axioms OPL180.support_subset_pivots_union
#print axioms OPL180.pivot_outside_disjoint
#print axioms OPL180.baseOn_mem
#print axioms OPL180.fill_finite_agree
#print axioms OPL180Prob.cylinder_law_univ
#print axioms OPL180Prob.cylinder_law_singleton
#print axioms OPL180Prob.finite_complement_mass_one
#print axioms OPL180Prob.filled_cylinder_bound
#print axioms OPL180Prob.chosen_word_spec
#print axioms OPL180Prob.finite_cylinder_word_bound
#print axioms OPL180Prob.cylinder_initial_ae_both
#print axioms OPL180Prob.bernoulli_weights_sum
#print axioms OPL180Prob.bernoulli_weight_le_max
#print axioms OPL180Prob.symmetric_bernoulli_cylinders_ae_both
#print axioms support_deduplicates
#print axioms empty_word_support
#print axioms shared_bit_marginal_control
#print axioms shared_bit_joint_control
#print axioms shared_bit_violates_product_bound
end OPL180CylinderAudit
