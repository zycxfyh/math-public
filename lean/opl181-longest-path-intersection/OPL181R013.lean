import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,11,6,15,17,13] 10 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,15,17] (maskVertices 26551) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,1] 8 := by
  exact prefix_safe_leaf 16 1 [16,3,12,11,6,15,17,14,0] (maskVertices 10166) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,5,7,4,10] 4 := by
  exact prefix_safe_leaf 16 10 [16,3,12,11,6,15,17,14,0,8,5,7,4] (maskVertices 1028) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,5,7,4,13] 4 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,15,17,14,0,8,5,7,4] (maskVertices 8706) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,5,7,4] 5 := by
  apply prefix_safe_branch 16 4 [16,3,12,11,6,15,17,14,0,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,5,7] 6 := by
  apply prefix_safe_branch 16 7 [16,3,12,11,6,15,17,14,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0,8,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,5] 7 := by
  apply prefix_safe_branch 16 5 [16,3,12,11,6,15,17,14,0,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0,8,5] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,9,1] 6 := by
  exact prefix_safe_leaf 16 1 [16,3,12,11,6,15,17,14,0,8,9] (maskVertices 9398) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8,9] 7 := by
  apply prefix_safe_branch 16 9 [16,3,12,11,6,15,17,14,0,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0,8] 8 := by
  apply prefix_safe_branch 16 8 [16,3,12,11,6,15,17,14,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,11,6,15,17,14,0] 9 := by
  apply prefix_safe_branch 16 0 [16,3,12,11,6,15,17,14] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,11,6,15,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1,9] 1 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1] (maskVertices 512) 18 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1,13] 1 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1] (maskVertices 8192) 5 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1] 2 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0] 3 := by
  apply prefix_safe_branch 16 0 [16,3,12,11,6,15,17,14,2,10,4,7,5,8] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,7,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8,9] 3 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,15,17,14,2,10,4,7,5,8] (maskVertices 8707) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5,8] 4 := by
  apply prefix_safe_branch 16 8 [16,3,12,11,6,15,17,14,2,10,4,7,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7,5] 5 := by
  apply prefix_safe_branch 16 5 [16,3,12,11,6,15,17,14,2,10,4,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,7] 6 := by
  apply prefix_safe_branch 16 7 [16,3,12,11,6,15,17,14,2,10,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,7] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,13,1,0] 4 := by
  exact prefix_safe_leaf 16 0 [16,3,12,11,6,15,17,14,2,10,4,13,1] (maskVertices 929) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,13,1,9,8] 3 := by
  exact prefix_safe_leaf 16 8 [16,3,12,11,6,15,17,14,2,10,4,13,1,9] (maskVertices 417) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,13,1,9] 4 := by
  apply prefix_safe_branch 16 9 [16,3,12,11,6,15,17,14,2,10,4,13,1] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,13,1] 5 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,15,17,14,2,10,4,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4,13] 6 := by
  apply prefix_safe_branch 16 13 [16,3,12,11,6,15,17,14,2,10,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10,4] 7 := by
  apply prefix_safe_branch 16 4 [16,3,12,11,6,15,17,14,2,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2,10] 8 := by
  apply prefix_safe_branch 16 10 [16,3,12,11,6,15,17,14,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,12,11,6,15,17,14,2] 9 := by
  apply prefix_safe_branch 16 2 [16,3,12,11,6,15,17,14] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,3,12,11,6,15,17,14,2] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 16 [16,3,12,11,6,15,17,14] 10 := by
  apply prefix_safe_branch 16 14 [16,3,12,11,6,15,17] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,11,6,15,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_27

theorem cert_R013_root : PrefixSafe 16 [16,3,12,11,6,15,17] 11 := by
  apply prefix_safe_branch 16 17 [16,3,12,11,6,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,11,6,15,17] →
        v = 13 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_28

end OPL181
