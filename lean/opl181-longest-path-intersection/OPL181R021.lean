import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3,2,10] 0 := by
  exact prefix_safe_leaf 16 10 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3,2] (maskVertices 1024) 2 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3,2] 1 := by
  apply prefix_safe_branch 16 2 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3,2] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_1

private theorem node_3 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3] 2 := by
  apply prefix_safe_branch 16 3 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,3] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12,10] 2 := by
  exact prefix_safe_leaf 16 10 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12] (maskVertices 1036) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12] 3 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,8,9,1,13,4,7,5,15,6,11] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6,11] 4 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,8,9,1,13,4,7,5,15,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15,6] 5 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,8,9,1,13,4,7,5,15] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5,15] 6 := by
  apply prefix_safe_branch 16 15 [16,17,14,0,8,9,1,13,4,7,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,5] 7 := by
  apply prefix_safe_branch 16 5 [16,17,14,0,8,9,1,13,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,6,11,12] 5 := by
  exact prefix_safe_leaf 16 12 [16,17,14,0,8,9,1,13,4,7,6,11] (maskVertices 5132) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,6,11] 6 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,8,9,1,13,4,7,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,6,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,17,14,0,8,9,1,13,4,7,6] (maskVertices 32800) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7,6] 7 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,8,9,1,13,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,7] 8 := by
  apply prefix_safe_branch 16 7 [16,17,14,0,8,9,1,13,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,7] 2 := by
  exact prefix_safe_leaf 16 7 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6] (maskVertices 32928) 11 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15,5,7] 0 := by
  exact prefix_safe_leaf 16 7 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15,5] (maskVertices 128) 0 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15,5] 1 := by
  apply prefix_safe_branch 16 5 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15,5] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15] 2 := by
  apply prefix_safe_branch 16 15 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6] 3 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,8,9,1,13,4,10,2,3,12,11] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12,11] 4 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,8,9,1,13,4,10,2,3,12] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3,12] 5 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,8,9,1,13,4,10,2,3] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2,3] 6 := by
  apply prefix_safe_branch 16 3 [16,17,14,0,8,9,1,13,4,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,2] 7 := by
  apply prefix_safe_branch 16 2 [16,17,14,0,8,9,1,13,4,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,12,3] 6 := by
  exact prefix_safe_leaf 16 3 [16,17,14,0,8,9,1,13,4,10,12] (maskVertices 12) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,12,11,6] 5 := by
  exact prefix_safe_leaf 16 6 [16,17,14,0,8,9,1,13,4,10,12,11] (maskVertices 32992) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,12,11] 6 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,8,9,1,13,4,10,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10,12] 7 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,8,9,1,13,4,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4,10] 8 := by
  apply prefix_safe_branch 16 10 [16,17,14,0,8,9,1,13,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 16 [16,17,14,0,8,9,1,13,4] 9 := by
  apply prefix_safe_branch 16 4 [16,17,14,0,8,9,1,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,0,8,9,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 16 [16,17,14,0,8,9,1,13] 10 := by
  apply prefix_safe_branch 16 13 [16,17,14,0,8,9,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,14,0,8,9,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

private theorem node_31 : PrefixSafe 16 [16,17,14,0,8,9,1] 11 := by
  apply prefix_safe_branch 16 1 [16,17,14,0,8,9] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_30

theorem cert_R021_root : PrefixSafe 16 [16,17,14,0,8,9] 12 := by
  apply prefix_safe_branch 16 9 [16,17,14,0,8] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_31

end OPL181
