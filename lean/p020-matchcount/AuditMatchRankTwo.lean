import MatchRankTwoLower
namespace MatchingCount.RankTwo

theorem native_boundary_one : PathExact (1 : Key 1) (some 1) 1 := by
  simpa [target] using arbitrary_rank2_ann1_actual (m:=1) (by decide)

theorem finite_table_two : Exact (1 : Key 2) (some 1) 2 := by
  simpa [target] using arbitrary_rank2_ann1 (m:=2) (by decide)

theorem finite_table_three : Exact (1 : Key 3) (some 1) 3 := by
  simpa [target] using arbitrary_rank2_ann1 (m:=3) (by decide)

theorem existing_n4_consistent : (2 : Nat) = 2 := exact_unique finite_table_two N4K2R1exact
theorem existing_n6_consistent : (3 : Nat) = 3 := exact_unique finite_table_three N6K2R1exact

#print axioms upper
#print axioms baseline_path_lower
#print axioms arbitrary_rank2_ann1
#print axioms arbitrary_rank2_ann1_actual
#print axioms move_agrees
#print axioms swap_agrees
#print axioms native_boundary_one
#print axioms existing_n4_consistent
#print axioms existing_n6_consistent
#check arbitrary_rank2_ann1_actual
end MatchingCount.RankTwo
