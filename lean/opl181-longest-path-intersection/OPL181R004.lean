import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,2,14,17,13,1,0] 10 := by
  exact prefix_safe_leaf 16 0 [16,3,2,14,17,13,1] (maskVertices 40945) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,2,14,17,13,1,9,8,0] 8 := by
  exact prefix_safe_leaf 16 0 [16,3,2,14,17,13,1,9,8] (maskVertices 1) 3 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,2,14,17,13,1,9,8,5] 8 := by
  exact prefix_safe_leaf 16 5 [16,3,2,14,17,13,1,9,8] (maskVertices 40176) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,2,14,17,13,1,9,8] 9 := by
  apply prefix_safe_branch 16 8 [16,3,2,14,17,13,1,9] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,14,17,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,2,14,17,13,1,9] 10 := by
  apply prefix_safe_branch 16 9 [16,3,2,14,17,13,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,2,14,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,2,14,17,13,1] 11 := by
  apply prefix_safe_branch 16 1 [16,3,2,14,17,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,14,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,3,2,14,17,13,4,7,5,8] 8 := by
  exact prefix_safe_leaf 16 8 [16,3,2,14,17,13,4,7,5] (maskVertices 771) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,3,2,14,17,13,4,7,5,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,3,2,14,17,13,4,7,5] (maskVertices 40000) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,3,2,14,17,13,4,7,5] 9 := by
  apply prefix_safe_branch 16 5 [16,3,2,14,17,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,14,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,2,14,17,13,4,7,6,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,3,2,14,17,13,4,7,6] (maskVertices 7168) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,3,2,14,17,13,4,7,6,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,3,2,14,17,13,4,7,6] (maskVertices 33571) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,2,14,17,13,4,7,6] 9 := by
  apply prefix_safe_branch 16 6 [16,3,2,14,17,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,14,17,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 16 [16,3,2,14,17,13,4,7] 10 := by
  apply prefix_safe_branch 16 7 [16,3,2,14,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,14,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,2,14,17,13,4,10,12,11,6] 7 := by
  exact prefix_safe_leaf 16 6 [16,3,2,14,17,13,4,10,12,11] (maskVertices 33763) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,3,2,14,17,13,4,10,12,11] 8 := by
  apply prefix_safe_branch 16 11 [16,3,2,14,17,13,4,10,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,3,2,14,17,13,4,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,2,14,17,13,4,10,12] 9 := by
  apply prefix_safe_branch 16 12 [16,3,2,14,17,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,3,2,14,17,13,4,10,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,2,14,17,13,4,10] 10 := by
  apply prefix_safe_branch 16 10 [16,3,2,14,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,3,2,14,17,13,4,10] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,2,14,17,13,4] 11 := by
  apply prefix_safe_branch 16 4 [16,3,2,14,17,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,2,14,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_17

theorem cert_R004_root : PrefixSafe 16 [16,3,2,14,17,13] 12 := by
  apply prefix_safe_branch 16 13 [16,3,2,14,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,2,14,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_18

end OPL181
