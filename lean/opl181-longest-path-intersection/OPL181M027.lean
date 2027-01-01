import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8,0,1,9] 3 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,14,2,10,4,7,5,8,0,1] (maskVertices 512) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8,0,1,13] 3 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,14,2,10,4,7,5,8,0,1] (maskVertices 8192) 5 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8,0,1] 4 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,14,2,10,4,7,5,8,0] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8,0] 5 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,14,2,10,4,7,5,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8,9] 5 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,14,2,10,4,7,5,8] (maskVertices 8707) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,8] 6 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,2,10,4,7,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5,15] 6 := by
  exact prefix_safe_leaf 11 15 [11,12,3,16,17,14,2,10,4,7,5] (maskVertices 32832) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,5] 7 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,14,2,10,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1,9] 1 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1] (maskVertices 512) 18 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1,13] 1 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1] (maskVertices 8192) 5 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1] 2 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0] 3 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,14,2,10,4,7,6,15,5,8] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6,15,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8,9] 3 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,14,2,10,4,7,6,15,5,8] (maskVertices 8707) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5,8] 4 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,2,10,4,7,6,15,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15,5] 5 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,14,2,10,4,7,6,15] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6,15,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6,15] 6 := by
  apply prefix_safe_branch 11 15 [11,12,3,16,17,14,2,10,4,7,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7,6] 7 := by
  apply prefix_safe_branch 11 6 [11,12,3,16,17,14,2,10,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7,6] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,7] 8 := by
  apply prefix_safe_branch 11 7 [11,12,3,16,17,14,2,10,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0,8,5,7] 3 := by
  exact prefix_safe_leaf 11 7 [11,12,3,16,17,14,2,10,4,13,1,0,8,5] (maskVertices 32960) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0,8,5,15] 3 := by
  exact prefix_safe_leaf 11 15 [11,12,3,16,17,14,2,10,4,13,1,0,8,5] (maskVertices 32960) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0,8,5] 4 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,14,2,10,4,13,1,0,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0,8,9] 4 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,14,2,10,4,13,1,0,8] (maskVertices 512) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0,8] 5 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,2,10,4,13,1,0] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,0] 6 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,14,2,10,4,13,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,9,8,0] 4 := by
  exact prefix_safe_leaf 11 0 [11,12,3,16,17,14,2,10,4,13,1,9,8] (maskVertices 1) 3 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,9,8,5] 4 := by
  exact prefix_safe_leaf 11 5 [11,12,3,16,17,14,2,10,4,13,1,9,8] (maskVertices 32992) 11 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_27 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,9,8] 5 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,2,10,4,13,1,9] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_25
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1,9] 6 := by
  apply prefix_safe_branch 11 9 [11,12,3,16,17,14,2,10,4,13,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

private theorem node_29 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13,1] 7 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,14,2,10,4,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4,13] 8 := by
  apply prefix_safe_branch 11 13 [11,12,3,16,17,14,2,10,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

private theorem node_31 : PrefixSafe 11 [11,12,3,16,17,14,2,10,4] 9 := by
  apply prefix_safe_branch 11 4 [11,12,3,16,17,14,2,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,16,17,14,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_30

theorem cert_M027_root : PrefixSafe 11 [11,12,3,16,17,14,2,10] 10 := by
  apply prefix_safe_branch 11 10 [11,12,3,16,17,14,2] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,12,3,16,17,14,2,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_31

end OPL181
