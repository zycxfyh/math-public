import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,8,0,1,13,17,14,2,3] 9 := by
  exact prefix_safe_leaf 9 3 [9,8,0,1,13,17,14,2] (maskVertices 105720) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,5,15,6,11,12] 2 := by
  exact prefix_safe_leaf 9 12 [9,8,0,1,13,17,14,2,10,4,7,5,15,6,11] (maskVertices 69640) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,5,15,6,11] 3 := by
  apply prefix_safe_branch 9 11 [9,8,0,1,13,17,14,2,10,4,7,5,15,6] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,5,15,6] 4 := by
  apply prefix_safe_branch 9 6 [9,8,0,1,13,17,14,2,10,4,7,5,15] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,5,15] 5 := by
  apply prefix_safe_branch 9 15 [9,8,0,1,13,17,14,2,10,4,7,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,5] 6 := by
  apply prefix_safe_branch 9 5 [9,8,0,1,13,17,14,2,10,4,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4,7,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7,6] 6 := by
  exact prefix_safe_leaf 9 6 [9,8,0,1,13,17,14,2,10,4,7] (maskVertices 104552) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4,7] 7 := by
  apply prefix_safe_branch 9 7 [9,8,0,1,13,17,14,2,10,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,4] 8 := by
  apply prefix_safe_branch 9 4 [9,8,0,1,13,17,14,2,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,12,3] 7 := by
  exact prefix_safe_leaf 9 3 [9,8,0,1,13,17,14,2,10,12] (maskVertices 65544) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,12,11] 7 := by
  exact prefix_safe_leaf 9 11 [9,8,0,1,13,17,14,2,10,12] (maskVertices 35056) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10,12] 8 := by
  apply prefix_safe_branch 9 12 [9,8,0,1,13,17,14,2,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,8,0,1,13,17,14,2,10] 9 := by
  apply prefix_safe_branch 9 10 [9,8,0,1,13,17,14,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,8,0,1,13,17,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,8,0,1,13,17,14,2] 10 := by
  apply prefix_safe_branch 9 2 [9,8,0,1,13,17,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,8,0,1,13,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 9 [9,8,0,1,13,17,14] 11 := by
  apply prefix_safe_branch 9 14 [9,8,0,1,13,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,8,0,1,13,17,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,8,0,1,13,17,15] 11 := by
  exact prefix_safe_leaf 9 15 [9,8,0,1,13,17] (maskVertices 122108) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,8,0,1,13,17,16] 11 := by
  exact prefix_safe_leaf 9 16 [9,8,0,1,13,17] (maskVertices 122108) 32 11
    (by decide) (by decide) (by decide) (by decide)

theorem cert_K020_root : PrefixSafe 9 [9,8,0,1,13,17] 12 := by
  apply prefix_safe_branch 9 17 [9,8,0,1,13] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,0,1,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_15
    · subst z
      exact node_16
    · subst z
      exact node_17

end OPL181
