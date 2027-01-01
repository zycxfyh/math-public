import OPL181PrefixSafe

namespace OPL181

/-- One actual 8-node rooted subtree of the hosted compact certificate.
    Opaque child lemmas have four actual pruning leaves and four branches.
    This is not a complete terminal proof. -/
private theorem pilot_node_1 : PrefixSafe 9 [9,8,5,7,6,11,12] 11 := by
  exact prefix_safe_leaf 9 12 [9,8,5,7,6,11] (maskVertices 259103) 26 11
    (by decide) (by decide) (by decide) (by decide)

private theorem pilot_node_2 : PrefixSafe 9 [9,8,5,7,6,11] 12 := by
  apply prefix_safe_branch 9 11 [9,8,5,7,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,8,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact pilot_node_1

private theorem pilot_node_3 : PrefixSafe 9 [9,8,5,7,6,15,17,13] 10 := by
  exact prefix_safe_leaf 9 13 [9,8,5,7,6,15,17] (maskVertices 97311) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem pilot_node_4 : PrefixSafe 9 [9,8,5,7,6,15,17,14] 10 := by
  exact prefix_safe_leaf 9 14 [9,8,5,7,6,15,17] (maskVertices 97311) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem pilot_node_5 : PrefixSafe 9 [9,8,5,7,6,15,17,16] 10 := by
  exact prefix_safe_leaf 9 16 [9,8,5,7,6,15,17] (maskVertices 97311) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem pilot_node_6 : PrefixSafe 9 [9,8,5,7,6,15,17] 11 := by
  apply prefix_safe_branch 9 17 [9,8,5,7,6,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,5,7,6,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact pilot_node_3
    · subst z
      exact pilot_node_4
    · subst z
      exact pilot_node_5

private theorem pilot_node_7 : PrefixSafe 9 [9,8,5,7,6,15] 12 := by
  apply prefix_safe_branch 9 15 [9,8,5,7,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,8,5,7,6,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact pilot_node_6

theorem pilot_root : PrefixSafe 9 [9,8,5,7,6] 13 := by
  apply prefix_safe_branch 9 6 [9,8,5,7] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact pilot_node_2
    · subst z
      exact pilot_node_7

end OPL181
