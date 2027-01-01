import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,5] 3 := by
  exact prefix_safe_leaf 11 5 [11,12,3,2,10,4,13,1,9,8,0,14,17,15] (maskVertices 224) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6,7,5] 1 := by
  exact prefix_safe_leaf 11 5 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6,7] (maskVertices 32) 0 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6,7] 2 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6,7] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6] 3 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,10,4,13,1,9,8,0,14,17,15] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0,14,17,15,6] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,15] 4 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,1,9,8,0,14,17] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17,16] 4 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,13,1,9,8,0,14,17] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14,17] 5 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,13,1,9,8,0,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0,14] 6 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,13,1,9,8,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,0] 7 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,13,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17,14] 2 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17] (maskVertices 16385) 10 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17] 3 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,13,1,9,8,5,7,6,15] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5,7,6,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7,6,15] 4 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,1,9,8,5,7,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5,7,6,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7,6] 5 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,10,4,13,1,9,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5,7,6] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,7] 6 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,10,4,13,1,9,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,15,6] 5 := by
  exact prefix_safe_leaf 11 6 [11,12,3,2,10,4,13,1,9,8,5,15] (maskVertices 192) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,15,17] 5 := by
  exact prefix_safe_leaf 11 17 [11,12,3,2,10,4,13,1,9,8,5,15] (maskVertices 212993) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5,15] 6 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,1,9,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8,5] 7 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,13,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,3,2,10,4,13,1,9,8] 8 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,13,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_19

theorem cert_M023_root : PrefixSafe 11 [11,12,3,2,10,4,13,1,9] 9 := by
  apply prefix_safe_branch 11 9 [11,12,3,2,10,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,2,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

end OPL181
