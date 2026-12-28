import LovaszBipartiteFinal

open LovaszMin.BipartiteFinal

#check LovaszMin.BipartiteStructure.original_tree
#check LovaszMin.BipartiteNativeTree.activeTree_isTree
#check LovaszMin.BipartiteUpper.singleton_bipartite_high_bound
#check LovaszMin.BipartiteParity.bipartite_r1_high_bound
#check LovaszMin.BipartiteSharp.sharp_distinct_roots
#check LovaszMin.BipartiteFinal.all_order_sharp
#print LovaszMin.BipartiteFinal.highValues
#print axioms LovaszMin.BipartiteRankMin.expansion_minimal
#print axioms LovaszMin.BipartiteLower.parent_family_witness
#print axioms LovaszBipartiteConstruction.explicit_parent_family
#print axioms LovaszMin.BipartiteSharp.sharp_distinct_roots
#print axioms LovaszMin.BipartiteParity.empty_tests_degree_one
#print axioms LovaszMin.BipartiteParity.bipartite_r1_high_bound
#print axioms sharp_even_tests
#print axioms sharp_odd_tests
#print axioms all_order_sharp

-- Exact attained native maxima; includes degenerate order and duplicate tests.
example : IsGreatest (highValues 0 4) 0 := by simpa using all_order_sharp 0 4 (by decide)
example : IsGreatest (highValues 1 4) 0 := by simpa using all_order_sharp 1 4 (by decide)
example : IsGreatest (highValues 5 4) 0 := by simpa using all_order_sharp 5 4 (by decide)
example : IsGreatest (highValues 7 4) 1 := by simpa using all_order_sharp 7 4 (by decide)
example : IsGreatest (highValues 9 4) 1 := by simpa using all_order_sharp 9 4 (by decide)
example : IsGreatest (highValues 11 4) 2 := by simpa using all_order_sharp 11 4 (by decide)
example : IsGreatest (highValues 13 4) 2 := by simpa using all_order_sharp 13 4 (by decide)
example : IsGreatest (highValues 19 6) 4 := by simpa using all_order_sharp 19 6 (by decide)
example : IsGreatest (highValues 19 2) 0 := by simpa using all_order_sharp 19 2 (by decide)
example : IsGreatest (highValues 20 6) 0 := by simpa using all_order_sharp 20 6 (by decide)

theorem reject_two_at_nine : 2 ∉ highValues 9 4 := by
  intro h
  have hh := (all_order_sharp 9 4 (by decide)).2 h
  have hn : (2:Nat) ≤ 1 := hh
  omega
theorem reject_three_at_thirteen : 3 ∉ highValues 13 4 := by
  intro h
  have hh := (all_order_sharp 13 4 (by decide)).2 h
  have hn : (3:Nat) ≤ 2 := hh
  omega
theorem reject_one_even : 1 ∉ highValues 20 6 := by
  intro h
  have hh := (all_order_sharp 20 6 (by decide)).2 h
  have hn : (1:Nat) ≤ 0 := hh
  omega
theorem reject_one_one_test : 1 ∉ highValues 19 1 := by
  intro h
  have hh := (all_order_sharp 19 1 (by decide)).2 h
  have hn : (1:Nat) ≤ 0 := hh
  omega

#print axioms reject_two_at_nine
#print axioms reject_three_at_thirteen
#print axioms reject_one_even
#print axioms reject_one_one_test
