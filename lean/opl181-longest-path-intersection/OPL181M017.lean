import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1,9] 2 := by
  exact prefix_safe_leaf 11 9 [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1] (maskVertices 512) 18 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1,13] 2 := by
  exact prefix_safe_leaf 11 13 [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1] (maskVertices 8192) 5 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1] 3 := by
  apply prefix_safe_branch 11 1 [11,6,15,17,14,2,3,12,10,4,7,5,8,0] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8,0] 4 := by
  apply prefix_safe_branch 11 0 [11,6,15,17,14,2,3,12,10,4,7,5,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,7,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8,9] 4 := by
  exact prefix_safe_leaf 11 9 [11,6,15,17,14,2,3,12,10,4,7,5,8] (maskVertices 8707) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5,8] 5 := by
  apply prefix_safe_branch 11 8 [11,6,15,17,14,2,3,12,10,4,7,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7,5] 6 := by
  apply prefix_safe_branch 11 5 [11,6,15,17,14,2,3,12,10,4,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,7] 7 := by
  apply prefix_safe_branch 11 7 [11,6,15,17,14,2,3,12,10,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,7] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,13,1,0] 5 := by
  exact prefix_safe_leaf 11 0 [11,6,15,17,14,2,3,12,10,4,13,1] (maskVertices 929) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,13,1,9,8] 4 := by
  exact prefix_safe_leaf 11 8 [11,6,15,17,14,2,3,12,10,4,13,1,9] (maskVertices 417) 11 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,13,1,9] 5 := by
  apply prefix_safe_branch 11 9 [11,6,15,17,14,2,3,12,10,4,13,1] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,13,1] 6 := by
  apply prefix_safe_branch 11 1 [11,6,15,17,14,2,3,12,10,4,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4,13] 7 := by
  apply prefix_safe_branch 11 13 [11,6,15,17,14,2,3,12,10,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10,4] 8 := by
  apply prefix_safe_branch 11 4 [11,6,15,17,14,2,3,12,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,17,14,2,3,12,10] 9 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,14,2,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,14,2,3,12,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,15,17,14,2,3,12] 10 := by
  apply prefix_safe_branch 11 12 [11,6,15,17,14,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,17,14,2,3,12] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,15,17,14,2,3,16] 10 := by
  exact prefix_safe_leaf 11 16 [11,6,15,17,14,2,3] (maskVertices 65536) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,6,15,17,14,2,3] 11 := by
  apply prefix_safe_branch 11 3 [11,6,15,17,14,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,17,14,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,17,14,2,10,4,7] 9 := by
  exact prefix_safe_leaf 11 7 [11,6,15,17,14,2,10,4] (maskVertices 9123) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,6,15,17,14,2,10,4,13,1,0] 7 := by
  exact prefix_safe_leaf 11 0 [11,6,15,17,14,2,10,4,13,1] (maskVertices 929) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,6,15,17,14,2,10,4,13,1,9] 7 := by
  exact prefix_safe_leaf 11 9 [11,6,15,17,14,2,10,4,13,1] (maskVertices 929) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,6,15,17,14,2,10,4,13,1] 8 := by
  apply prefix_safe_branch 11 1 [11,6,15,17,14,2,10,4,13] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,17,14,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,15,17,14,2,10,4,13] 9 := by
  apply prefix_safe_branch 11 13 [11,6,15,17,14,2,10,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,17,14,2,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 11 [11,6,15,17,14,2,10,4] 10 := by
  apply prefix_safe_branch 11 4 [11,6,15,17,14,2,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,17,14,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 11 [11,6,15,17,14,2,10,12] 10 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,14,2,10] (maskVertices 69640) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,6,15,17,14,2,10] 11 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,14,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

theorem cert_M017_root : PrefixSafe 11 [11,6,15,17,14,2] 12 := by
  apply prefix_safe_branch 11 2 [11,6,15,17,14] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_26

end OPL181
