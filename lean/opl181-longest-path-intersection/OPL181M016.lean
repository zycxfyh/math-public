import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10,2,3,12] 4 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,14,0,8,5,7,4,10,2,3] (maskVertices 4096) 2 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10,2,3,16] 4 := by
  exact prefix_safe_leaf 11 16 [11,6,15,17,14,0,8,5,7,4,10,2,3] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10,2,3] 5 := by
  apply prefix_safe_branch 11 3 [11,6,15,17,14,0,8,5,7,4,10,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,17,14,0,8,5,7,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10,2] 6 := by
  apply prefix_safe_branch 11 2 [11,6,15,17,14,0,8,5,7,4,10] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,17,14,0,8,5,7,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10,12] 6 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,14,0,8,5,7,4,10] (maskVertices 69644) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,10] 7 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,14,0,8,5,7,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,14,0,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4,13] 7 := by
  exact prefix_safe_leaf 11 13 [11,6,15,17,14,0,8,5,7,4] (maskVertices 8706) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7,4] 8 := by
  apply prefix_safe_branch 11 4 [11,6,15,17,14,0,8,5,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,17,14,0,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,17,14,0,8,5,7] 9 := by
  apply prefix_safe_branch 11 7 [11,6,15,17,14,0,8,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,6,15,17,14,0,8,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,15,17,14,0,8,5] 10 := by
  apply prefix_safe_branch 11 5 [11,6,15,17,14,0,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,6,15,17,14,0,8,5] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,7] 6 := by
  exact prefix_safe_leaf 11 7 [11,6,15,17,14,0,8,9,1,13,4] (maskVertices 160) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10,2,3,12] 3 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,14,0,8,9,1,13,4,10,2,3] (maskVertices 4096) 2 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10,2,3,16] 3 := by
  exact prefix_safe_leaf 11 16 [11,6,15,17,14,0,8,9,1,13,4,10,2,3] (maskVertices 65536) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10,2,3] 4 := by
  apply prefix_safe_branch 11 3 [11,6,15,17,14,0,8,9,1,13,4,10,2] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10,2] 5 := by
  apply prefix_safe_branch 11 2 [11,6,15,17,14,0,8,9,1,13,4,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10,12] 5 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,14,0,8,9,1,13,4,10] (maskVertices 69644) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4,10] 6 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,14,0,8,9,1,13,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13,4] 7 := by
  apply prefix_safe_branch 11 4 [11,6,15,17,14,0,8,9,1,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1,13] 8 := by
  apply prefix_safe_branch 11 13 [11,6,15,17,14,0,8,9,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,15,17,14,0,8,9,1] 9 := by
  apply prefix_safe_branch 11 1 [11,6,15,17,14,0,8,9] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,17,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,17,14,0,8,9] 10 := by
  apply prefix_safe_branch 11 9 [11,6,15,17,14,0,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

theorem cert_M016_root : PrefixSafe 11 [11,6,15,17,14,0,8] 11 := by
  apply prefix_safe_branch 11 8 [11,6,15,17,14,0] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,17,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_21

end OPL181
