import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,0] 5 := by
  exact prefix_safe_leaf 16 0 [16,3,12,11,6,15,5,7,4,10,2,14] (maskVertices 140035) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1,0] 2 := by
  exact prefix_safe_leaf 16 0 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1] (maskVertices 769) 18 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1,9,8] 1 := by
  exact prefix_safe_leaf 16 8 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1,9] (maskVertices 257) 10 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1,9] 2 := by
  apply prefix_safe_branch 16 9 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1] 3 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,15,5,7,4,10,2,14,17,13] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2,14,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17,13] 4 := by
  apply prefix_safe_branch 16 13 [16,3,12,11,6,15,5,7,4,10,2,14,17] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2,14,17,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14,17] 5 := by
  apply prefix_safe_branch 16 17 [16,3,12,11,6,15,5,7,4,10,2,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2,14,17] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2,14] 6 := by
  apply prefix_safe_branch 16 14 [16,3,12,11,6,15,5,7,4,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10,2] 7 := by
  apply prefix_safe_branch 16 2 [16,3,12,11,6,15,5,7,4,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,10] 8 := by
  apply prefix_safe_branch 16 10 [16,3,12,11,6,15,5,7,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,10] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,0] 6 := by
  exact prefix_safe_leaf 16 0 [16,3,12,11,6,15,5,7,4,13,1] (maskVertices 149253) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14,2] 2 := by
  exact prefix_safe_leaf 16 2 [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14] (maskVertices 1028) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14,17] 2 := by
  exact prefix_safe_leaf 16 17 [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14] (maskVertices 131072) 6 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14] 3 := by
  apply prefix_safe_branch 16 14 [16,3,12,11,6,15,5,7,4,13,1,9,8,0] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,1,9,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9,8,0] 4 := by
  apply prefix_safe_branch 16 0 [16,3,12,11,6,15,5,7,4,13,1,9,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9,8] 5 := by
  apply prefix_safe_branch 16 8 [16,3,12,11,6,15,5,7,4,13,1,9] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,1,9,8] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1,9] 6 := by
  apply prefix_safe_branch 16 9 [16,3,12,11,6,15,5,7,4,13,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,1] 7 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,15,5,7,4,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,17,14,0] 5 := by
  exact prefix_safe_leaf 16 0 [16,3,12,11,6,15,5,7,4,13,17,14] (maskVertices 771) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,17,14,2] 5 := by
  exact prefix_safe_leaf 16 2 [16,3,12,11,6,15,5,7,4,13,17,14] (maskVertices 1028) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,17,14] 6 := by
  apply prefix_safe_branch 16 14 [16,3,12,11,6,15,5,7,4,13,17] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13,17] 7 := by
  apply prefix_safe_branch 16 17 [16,3,12,11,6,15,5,7,4,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13,17] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4,13] 8 := by
  apply prefix_safe_branch 16 13 [16,3,12,11,6,15,5,7,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,12,11,6,15,5,7,4] 9 := by
  apply prefix_safe_branch 16 4 [16,3,12,11,6,15,5,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,11,6,15,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_23

theorem cert_R012_root : PrefixSafe 16 [16,3,12,11,6,15,5,7] 10 := by
  apply prefix_safe_branch 16 7 [16,3,12,11,6,15,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,11,6,15,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

end OPL181
