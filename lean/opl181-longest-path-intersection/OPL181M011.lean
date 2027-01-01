import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,8,0,14,2,3] 9 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,8,0,14,2] (maskVertices 210586) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10,4] 8 := by
  exact prefix_safe_leaf 11 4 [11,6,15,5,8,0,14,2,10] (maskVertices 209562) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10,12,3,16,17] 5 := by
  exact prefix_safe_leaf 11 17 [11,6,15,5,8,0,14,2,10,12,3,16] (maskVertices 139922) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10,12,3,16] 6 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,8,0,14,2,10,12,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,8,0,14,2,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10,12,3] 7 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,8,0,14,2,10,12] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,8,0,14,2,10,12,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10,12] 8 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,8,0,14,2,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,8,0,14,2,10,12] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,5,8,0,14,2,10] 9 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,8,0,14,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,8,0,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,5,8,0,14,2] 10 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,8,0,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,1] 8 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,8,0,14,17,13] (maskVertices 514) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,4,7] 7 := by
  exact prefix_safe_leaf 11 7 [11,6,15,5,8,0,14,17,13,4] (maskVertices 128) 11 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,4,10,2] 6 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,8,0,14,17,13,4,10] (maskVertices 69644) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,4,10,12] 6 := by
  exact prefix_safe_leaf 11 12 [11,6,15,5,8,0,14,17,13,4,10] (maskVertices 69644) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,4,10] 7 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,8,0,14,17,13,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,8,0,14,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13,4] 8 := by
  apply prefix_safe_branch 11 4 [11,6,15,5,8,0,14,17,13] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,5,8,0,14,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,5,8,0,14,17,13] 9 := by
  apply prefix_safe_branch 11 13 [11,6,15,5,8,0,14,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,5,8,0,14,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3,2] 7 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,8,0,14,17,16,3] (maskVertices 13974) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3,12,10,2] 5 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,8,0,14,17,16,3,12,10] (maskVertices 4) 2 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3,12,10,4] 5 := by
  exact prefix_safe_leaf 11 4 [11,6,15,5,8,0,14,17,16,3,12,10] (maskVertices 8850) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3,12,10] 6 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,8,0,14,17,16,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,8,0,14,17,16,3,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3,12] 7 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,8,0,14,17,16,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,8,0,14,17,16,3,12] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16,3] 8 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,8,0,14,17,16] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,8,0,14,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,15,5,8,0,14,17,16] 9 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,8,0,14,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,8,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,15,5,8,0,14,17] 10 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,8,0,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,8,0,14,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_22

theorem cert_M011_root : PrefixSafe 11 [11,6,15,5,8,0,14] 11 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,8,0] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_23

end OPL181
