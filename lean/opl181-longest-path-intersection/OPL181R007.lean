import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,7,4] 4 := by
  exact prefix_safe_leaf 16 4 [16,3,12,10,2,14,17,13,1,0,8,5,7] (maskVertices 16) 5 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,7,6,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,17,13,1,0,8,5,7,6] (maskVertices 2048) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,7,6,15] 3 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,17,13,1,0,8,5,7,6] (maskVertices 32768) 1 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,7,6] 4 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,17,13,1,0,8,5,7] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,7] 5 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,17,13,1,0,8,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,17,13,1,0,8,5] (maskVertices 35024) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,5] 6 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,17,13,1,0,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8,9] 6 := by
  exact prefix_safe_leaf 16 9 [16,3,12,10,2,14,17,13,1,0,8] (maskVertices 512) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0,8] 7 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,17,13,1,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,0] 8 := by
  apply prefix_safe_branch 16 0 [16,3,12,10,2,14,17,13,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,0] 6 := by
  exact prefix_safe_leaf 16 0 [16,3,12,10,2,14,17,13,1,9,8] (maskVertices 1) 3 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,7,4] 4 := by
  exact prefix_safe_leaf 16 4 [16,3,12,10,2,14,17,13,1,9,8,5,7] (maskVertices 16) 5 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,7,6,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,17,13,1,9,8,5,7,6] (maskVertices 2048) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,7,6,15] 3 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,17,13,1,9,8,5,7,6] (maskVertices 32768) 1 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,7,6] 4 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,17,13,1,9,8,5,7] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,7] 5 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,17,13,1,9,8,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,9,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,17,13,1,9,8,5] (maskVertices 35024) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8,5] 6 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,17,13,1,9,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9,8] 7 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,17,13,1,9] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,12,10,2,14,17,13,1,9] 8 := by
  apply prefix_safe_branch 16 9 [16,3,12,10,2,14,17,13,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

theorem cert_R007_root : PrefixSafe 16 [16,3,12,10,2,14,17,13,1] 9 := by
  apply prefix_safe_branch 16 1 [16,3,12,10,2,14,17,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,10,2,14,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_20

end OPL181
