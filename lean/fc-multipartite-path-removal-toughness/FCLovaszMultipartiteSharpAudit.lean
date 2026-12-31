import FCLovaszMultipartiteSharp
open FCLovaszMultipartite

example : MultipartiteGood 3 6 :=
  (multipartite_good_iff 3 6 (by decide)).mpr (by decide)

example : ¬ MultipartiteGood 3 5 := by
  intro h
  have hr := (multipartite_good_iff 3 5 (by decide)).mp h
  omega

example : IsLeast {t : ℕ | MultipartiteGood 2 t} 5 :=
  multipartite_threshold_isLeast 2 (by decide)

#print axioms outside_labelK_zero
#print axioms outside_labelK_one
#print axioms outside_labelK_two
#print axioms labelK_initial
#print axioms labelK_cut
#print axioms labelK_no_removable_walk
#print axioms multipartite_good_iff
#print axioms multipartite_threshold_isLeast
