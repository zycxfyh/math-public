import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,5,8] 7 := by
  exact prefix_safe_leaf 16 8 [16,17,14,2,3,12,10,4,7,5] (maskVertices 8963) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,5,15] 7 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,7,5] (maskVertices 34880) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,5] 8 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,3,12,10,4,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,3,12,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,6,11] 7 := by
  exact prefix_safe_leaf 16 11 [16,17,14,2,3,12,10,4,7,6] (maskVertices 2048) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,6,15] 7 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,7,6] (maskVertices 41763) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7,6] 8 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,3,12,10,4,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,3,12,10,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,14,2,3,12,10,4,7] 9 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,3,12,10,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,3,12,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6,11] 2 := by
  exact prefix_safe_leaf 16 11 [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6] (maskVertices 2048) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6,15] 2 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6] (maskVertices 32768) 1 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6] 3 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,3,12,10,4,13,1,0,8,5,7] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5,7] 4 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,3,12,10,4,13,1,0,8,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,13,1,0,8,5] (maskVertices 35008) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,5] 5 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,3,12,10,4,13,1,0,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8,9] 5 := by
  exact prefix_safe_leaf 16 9 [16,17,14,2,3,12,10,4,13,1,0,8] (maskVertices 512) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0,8] 6 := by
  apply prefix_safe_branch 16 8 [16,17,14,2,3,12,10,4,13,1,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,0] 7 := by
  apply prefix_safe_branch 16 0 [16,17,14,2,3,12,10,4,13,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,0] 5 := by
  exact prefix_safe_leaf 16 0 [16,17,14,2,3,12,10,4,13,1,9,8] (maskVertices 1) 3 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6,11] 2 := by
  exact prefix_safe_leaf 16 11 [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6] (maskVertices 2048) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6,15] 2 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6] (maskVertices 32768) 1 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6] 3 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,3,12,10,4,13,1,9,8,5,7] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5,7] 4 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,3,12,10,4,13,1,9,8,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,3,12,10,4,13,1,9,8,5] (maskVertices 35008) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8,5] 5 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,3,12,10,4,13,1,9,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9,8] 6 := by
  apply prefix_safe_branch 16 8 [16,17,14,2,3,12,10,4,13,1,9] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1,9] 7 := by
  apply prefix_safe_branch 16 9 [16,17,14,2,3,12,10,4,13,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13,1] 8 := by
  apply prefix_safe_branch 16 1 [16,17,14,2,3,12,10,4,13] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,17,14,2,3,12,10,4,13] 9 := by
  apply prefix_safe_branch 16 13 [16,17,14,2,3,12,10,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,14,2,3,12,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 16 [16,17,14,2,3,12,10,4] 10 := by
  apply prefix_safe_branch 16 4 [16,17,14,2,3,12,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,2,3,12,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_27

theorem cert_R023_root : PrefixSafe 16 [16,17,14,2,3,12,10] 11 := by
  apply prefix_safe_branch 16 10 [16,17,14,2,3,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,2,3,12,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

end OPL181
