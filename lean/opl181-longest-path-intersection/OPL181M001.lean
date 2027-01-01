import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,7,4,13,1,0,8,5,15,17,14] 6 := by
  exact prefix_safe_leaf 11 14 [11,6,7,4,13,1,0,8,5,15,17] (maskVertices 87052) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,7,4,13,1,0,8,5,15,17,16] 6 := by
  exact prefix_safe_leaf 11 16 [11,6,7,4,13,1,0,8,5,15,17] (maskVertices 87052) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,7,4,13,1,0,8,5,15,17] 7 := by
  apply prefix_safe_branch 11 17 [11,6,7,4,13,1,0,8,5,15] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,4,13,1,0,8,5,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,7,4,13,1,0,8,5,15] 8 := by
  apply prefix_safe_branch 11 15 [11,6,7,4,13,1,0,8,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,6,7,4,13,1,0,8,5,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,7,4,13,1,0,8,5] 9 := by
  apply prefix_safe_branch 11 5 [11,6,7,4,13,1,0,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,6,7,4,13,1,0,8,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,7,4,13,1,0,8,9] 9 := by
  exact prefix_safe_leaf 11 9 [11,6,7,4,13,1,0,8] (maskVertices 512) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,6,7,4,13,1,0,8] 10 := by
  apply prefix_safe_branch 11 8 [11,6,7,4,13,1,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,7,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,7,4,13,1,0,14] 10 := by
  exact prefix_safe_leaf 11 14 [11,6,7,4,13,1,0] (maskVertices 251692) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,6,7,4,13,1,0] 11 := by
  apply prefix_safe_branch 11 0 [11,6,7,4,13,1] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,7,4,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14,2] 7 := by
  exact prefix_safe_leaf 11 2 [11,6,7,4,13,1,9,8,0,14] (maskVertices 234540) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14,17,15] 6 := by
  exact prefix_safe_leaf 11 15 [11,6,7,4,13,1,9,8,0,14,17] (maskVertices 32800) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14,17,16,3] 5 := by
  exact prefix_safe_leaf 11 3 [11,6,7,4,13,1,9,8,0,14,17,16] (maskVertices 5132) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14,17,16] 6 := by
  apply prefix_safe_branch 11 16 [11,6,7,4,13,1,9,8,0,14,17] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,7,4,13,1,9,8,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14,17] 7 := by
  apply prefix_safe_branch 11 17 [11,6,7,4,13,1,9,8,0,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,4,13,1,9,8,0,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0,14] 8 := by
  apply prefix_safe_branch 11 14 [11,6,7,4,13,1,9,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,4,13,1,9,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,7,4,13,1,9,8,0] 9 := by
  apply prefix_safe_branch 11 0 [11,6,7,4,13,1,9,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,7,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,7,4,13,1,9,8,5] 9 := by
  exact prefix_safe_leaf 11 5 [11,6,7,4,13,1,9,8] (maskVertices 250925) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,6,7,4,13,1,9,8] 10 := by
  apply prefix_safe_branch 11 8 [11,6,7,4,13,1,9] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,7,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,7,4,13,1,9] 11 := by
  apply prefix_safe_branch 11 9 [11,6,7,4,13,1] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,7,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,7,4,13,1] 12 := by
  apply prefix_safe_branch 11 1 [11,6,7,4,13] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,7,4,13,17,14,0] 10 := by
  exact prefix_safe_leaf 11 0 [11,6,7,4,13,17,14] (maskVertices 33571) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,6,7,4,13,17,14,2] 10 := by
  exact prefix_safe_leaf 11 2 [11,6,7,4,13,17,14] (maskVertices 70668) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,6,7,4,13,17,14] 11 := by
  apply prefix_safe_branch 11 14 [11,6,7,4,13,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,4,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,6,7,4,13,17,15] 11 := by
  exact prefix_safe_leaf 11 15 [11,6,7,4,13,17] (maskVertices 120623) 26 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 11 [11,6,7,4,13,17,16] 11 := by
  exact prefix_safe_leaf 11 16 [11,6,7,4,13,17] (maskVertices 120623) 26 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,6,7,4,13,17] 12 := by
  apply prefix_safe_branch 11 17 [11,6,7,4,13] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,4,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_23
    · subst z
      exact node_24
    · subst z
      exact node_25

theorem cert_M001_root : PrefixSafe 11 [11,6,7,4,13] 13 := by
  apply prefix_safe_branch 11 13 [11,6,7,4] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_26

end OPL181
