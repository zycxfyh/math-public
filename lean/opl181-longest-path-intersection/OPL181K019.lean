import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3,2,10] 3 := by
  exact prefix_safe_leaf 9 10 [9,8,0,1,13,4,7,5,15,6,11,12,3,2] (maskVertices 1024) 2 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3,2,14] 3 := by
  exact prefix_safe_leaf 9 14 [9,8,0,1,13,4,7,5,15,6,11,12,3,2] (maskVertices 212992) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3,2] 4 := by
  apply prefix_safe_branch 9 2 [9,8,0,1,13,4,7,5,15,6,11,12,3] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3,16,17] 3 := by
  exact prefix_safe_leaf 9 17 [9,8,0,1,13,4,7,5,15,6,11,12,3,16] (maskVertices 148484) 17 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3,16] 4 := by
  apply prefix_safe_branch 9 16 [9,8,0,1,13,4,7,5,15,6,11,12,3] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6,11,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,3] 5 := by
  apply prefix_safe_branch 9 3 [9,8,0,1,13,4,7,5,15,6,11,12] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6,11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12,10] 5 := by
  exact prefix_safe_leaf 9 10 [9,8,0,1,13,4,7,5,15,6,11,12] (maskVertices 214028) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11,12] 6 := by
  apply prefix_safe_branch 9 12 [9,8,0,1,13,4,7,5,15,6,11] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6,11] 7 := by
  apply prefix_safe_branch 9 11 [9,8,0,1,13,4,7,5,15,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,6] 8 := by
  apply prefix_safe_branch 9 6 [9,8,0,1,13,4,7,5,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,17,14] 7 := by
  exact prefix_safe_leaf 9 14 [9,8,0,1,13,4,7,5,15,17] (maskVertices 89164) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,17,16] 7 := by
  exact prefix_safe_leaf 9 16 [9,8,0,1,13,4,7,5,15,17] (maskVertices 89164) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15,17] 8 := by
  apply prefix_safe_branch 9 17 [9,8,0,1,13,4,7,5,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,8,0,1,13,4,7,5,15] 9 := by
  apply prefix_safe_branch 9 15 [9,8,0,1,13,4,7,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,8,0,1,13,4,7,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 9 [9,8,0,1,13,4,7,5] 10 := by
  apply prefix_safe_branch 9 5 [9,8,0,1,13,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,8,0,1,13,4,7,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,8,0,1,13,4,7,6,11] 9 := by
  exact prefix_safe_leaf 9 11 [9,8,0,1,13,4,7,6] (maskVertices 252972) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,8,0,1,13,4,7,6,15,5] 8 := by
  exact prefix_safe_leaf 9 5 [9,8,0,1,13,4,7,6,15] (maskVertices 32) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 9 [9,8,0,1,13,4,7,6,15,17,14] 7 := by
  exact prefix_safe_leaf 9 14 [9,8,0,1,13,4,7,6,15,17] (maskVertices 89100) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,8,0,1,13,4,7,6,15,17,16] 7 := by
  exact prefix_safe_leaf 9 16 [9,8,0,1,13,4,7,6,15,17] (maskVertices 89100) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,8,0,1,13,4,7,6,15,17] 8 := by
  apply prefix_safe_branch 9 17 [9,8,0,1,13,4,7,6,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,0,1,13,4,7,6,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,8,0,1,13,4,7,6,15] 9 := by
  apply prefix_safe_branch 9 15 [9,8,0,1,13,4,7,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,8,0,1,13,4,7,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 9 [9,8,0,1,13,4,7,6] 10 := by
  apply prefix_safe_branch 9 6 [9,8,0,1,13,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,8,0,1,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_21

theorem cert_K019_root : PrefixSafe 9 [9,8,0,1,13,4,7] 11 := by
  apply prefix_safe_branch 9 7 [9,8,0,1,13,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,8,0,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_22

end OPL181
