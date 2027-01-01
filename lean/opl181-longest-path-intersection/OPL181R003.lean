import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,2,10,12,11,6,7,4] 9 := by
  exact prefix_safe_leaf 16 4 [16,3,2,10,12,11,6,7] (maskVertices 189235) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,2,10,12,11,6,7,5,8] 8 := by
  exact prefix_safe_leaf 16 8 [16,3,2,10,12,11,6,7,5] (maskVertices 189203) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,2,10,12,11,6,7,5,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,12,11,6,7,5] (maskVertices 189203) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,2,10,12,11,6,7,5] 9 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,12,11,6,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,12,11,6,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,2,10,12,11,6,7] 10 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,12,11,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,12,11,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,1,0] 4 := by
  exact prefix_safe_leaf 16 0 [16,3,2,10,12,11,6,15,5,7,4,13,1] (maskVertices 148225) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,1,9] 4 := by
  exact prefix_safe_leaf 16 9 [16,3,2,10,12,11,6,15,5,7,4,13,1] (maskVertices 148225) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,1] 5 := by
  apply prefix_safe_branch 16 1 [16,3,2,10,12,11,6,15,5,7,4,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,1] 2 := by
  exact prefix_safe_leaf 16 1 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0] (maskVertices 770) 18 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8,9,1] 0 := by
  exact prefix_safe_leaf 16 1 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8,9] (maskVertices 2) 3 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8,9] 1 := by
  apply prefix_safe_branch 16 9 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8] 2 := by
  apply prefix_safe_branch 16 8 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0,8] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0] 3 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,12,11,6,15,5,7,4,13,17,14] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17,14] 4 := by
  apply prefix_safe_branch 16 14 [16,3,2,10,12,11,6,15,5,7,4,13,17] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,17,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13,17] 5 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,12,11,6,15,5,7,4,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13,17] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4,13] 6 := by
  apply prefix_safe_branch 16 13 [16,3,2,10,12,11,6,15,5,7,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7,4] 7 := by
  apply prefix_safe_branch 16 4 [16,3,2,10,12,11,6,15,5,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7,4] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,7] 8 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,12,11,6,15,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5,8] 8 := by
  exact prefix_safe_leaf 16 8 [16,3,2,10,12,11,6,15,5] (maskVertices 156563) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,3,2,10,12,11,6,15,5] 9 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,12,11,6,15] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,12,11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17,13] 8 := by
  exact prefix_safe_leaf 16 13 [16,3,2,10,12,11,6,15,17] (maskVertices 25523) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17,14,0,1] 6 := by
  exact prefix_safe_leaf 16 1 [16,3,2,10,12,11,6,15,17,14,0] (maskVertices 9138) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17,14,0,8] 6 := by
  exact prefix_safe_leaf 16 8 [16,3,2,10,12,11,6,15,17,14,0] (maskVertices 9138) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17,14,0] 7 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,12,11,6,15,17,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,12,11,6,15,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17,14] 8 := by
  apply prefix_safe_branch 16 14 [16,3,2,10,12,11,6,15,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,10,12,11,6,15,17,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 16 [16,3,2,10,12,11,6,15,17] 9 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,12,11,6,15] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,12,11,6,15,17] →
        v = 13 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,2,10,12,11,6,15] 10 := by
  apply prefix_safe_branch 16 15 [16,3,2,10,12,11,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,2,10,12,11,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 16 [16,3,2,10,12,11,6] 11 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,12,11] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 16 [16,3,2,10,12,11] 12 := by
  apply prefix_safe_branch 16 11 [16,3,2,10,12] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,3,2,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

theorem cert_R003_root : PrefixSafe 16 [16,3,2,10,12] 13 := by
  apply prefix_safe_branch 16 12 [16,3,2,10] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,3,2,10,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

end OPL181
