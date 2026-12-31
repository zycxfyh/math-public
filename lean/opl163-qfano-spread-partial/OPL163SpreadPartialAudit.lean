import OPL163SpreadModel
namespace OPL163
#print axioms search_complete
#print axioms search_eq
#print axioms line_pair_model
#print axioms listed_line_valid
#print axioms spread_complete
#print axioms dot_plus
#print axioms zeroLabel_iff
#print axioms zero3_iff
#print axioms zero4_iff
#print axioms mem_later
#print axioms mem_third
#print axioms mem_fourth

example : good3 39 46 50 = 2 ∧
    Disjoint (spread 39) (spread 46) ∧ Disjoint (spread 39) (spread 50) ∧
    Disjoint (spread 46) (spread 50) := by decide
example : good3 39 46 48 = 7 ∧
    Disjoint (spread 39) (spread 46) ∧ Disjoint (spread 39) (spread 48) ∧
    Disjoint (spread 46) (spread 48) := by decide
example : good4 31 35 41 54 = 2 ∧
    Disjoint (spread 31) (spread 35) ∧ Disjoint (spread 31) (spread 41) ∧
    Disjoint (spread 31) (spread 54) ∧ Disjoint (spread 35) (spread 41) ∧
    Disjoint (spread 35) (spread 54) ∧ Disjoint (spread 41) (spread 54) := by decide
example : good4 31 36 43 48 = 7 ∧
    Disjoint (spread 31) (spread 36) ∧ Disjoint (spread 31) (spread 43) ∧
    Disjoint (spread 31) (spread 48) ∧ Disjoint (spread 36) (spread 43) ∧
    Disjoint (spread 36) (spread 48) ∧ Disjoint (spread 43) (spread 48) := by decide
end OPL163
