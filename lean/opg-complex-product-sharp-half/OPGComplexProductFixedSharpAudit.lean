import OPGComplexProductFixedSharp
open scoped BigOperators
open OPGComplexProduct
example : FixedConstant 3 (1/2) := (fixed_sharp 1).1
example : ¬ FixedConstant 3 (1/3) := by
  intro H
  have h := (fixed_sharp 1).2 (1/3) H
  norm_num at h
example : FixedConstant 1 (-1) := fixed_one_all _
#print axioms fixedWitness_unit
#print axioms fixedWitness_mean
#print axioms fixedWitness_product
#print axioms fixedWitness_error
#print axioms fixedWitness_variance
#print axioms bernoulli_decrease
#print axioms fixed_counterexample
#print axioms fixed_sharp
#print axioms fixed_one_all
#print axioms two_equality
