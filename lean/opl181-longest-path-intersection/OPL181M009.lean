import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,8] 8 := by
  exact prefix_safe_leaf 11 8 [11,6,15,5,7,4,13,1,0] (maskVertices 768) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,14,2] 7 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,7,4,13,1,0,14] (maskVertices 201740) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,14,17,16,3] 5 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,7,4,13,1,0,14,17,16] (maskVertices 5132) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,14,17,16] 6 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,7,4,13,1,0,14,17] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,7,4,13,1,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,14,17] 7 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,7,4,13,1,0,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,7,4,13,1,0,14,17] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0,14] 8 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,13,1,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,13,1,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,5,7,4,13,1,0] 9 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,7,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,7,4,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,3] 4 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,7,4,13,1,9,8,0,14,2] (maskVertices 201736) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3,16,17] 0 := by
  exact prefix_safe_leaf 11 17 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3,16] (maskVertices 131072) 17 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3,16] 1 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3] 2 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12] 3 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,7,4,13,1,9,8,0,14,2,10] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,2,10,12] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2,10] 4 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,7,4,13,1,9,8,0,14,2] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,2,10] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,2] 5 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,7,4,13,1,9,8,0,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,2] 2 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3] (maskVertices 5124) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12,10,2] 0 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12,10] (maskVertices 4) 2 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12,10] 1 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12,10] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12] 2 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3,12] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3] 3 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,7,4,13,1,9,8,0,14,17,16] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17,16] 4 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,7,4,13,1,9,8,0,14,17] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14,17] 5 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,7,4,13,1,9,8,0,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14,17] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0,14] 6 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,13,1,9,8,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8,0] 7 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,7,4,13,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9,8] 8 := by
  apply prefix_safe_branch 11 8 [11,6,15,5,7,4,13,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9,8] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,6,15,5,7,4,13,1,9] 9 := by
  apply prefix_safe_branch 11 9 [11,6,15,5,7,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,5,7,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

theorem cert_M009_root : PrefixSafe 11 [11,6,15,5,7,4,13,1] 10 := by
  apply prefix_safe_branch 11 1 [11,6,15,5,7,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,5,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_25

end OPL181
