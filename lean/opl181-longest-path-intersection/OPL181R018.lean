import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6,7] 7 := by
  exact prefix_safe_leaf 16 7 [16,17,13,4,10,2,3,12,11,6] (maskVertices 50083) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6,15,5,7] 5 := by
  exact prefix_safe_leaf 16 7 [16,17,13,4,10,2,3,12,11,6,15,5] (maskVertices 128) 0 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6,15,5,8] 5 := by
  exact prefix_safe_leaf 16 8 [16,17,13,4,10,2,3,12,11,6,15,5] (maskVertices 17155) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6,15,5] 6 := by
  apply prefix_safe_branch 16 5 [16,17,13,4,10,2,3,12,11,6,15] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,4,10,2,3,12,11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6,15] 7 := by
  apply prefix_safe_branch 16 15 [16,17,13,4,10,2,3,12,11,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,13,4,10,2,3,12,11,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11,6] 8 := by
  apply prefix_safe_branch 16 6 [16,17,13,4,10,2,3,12,11] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,4,10,2,3,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,13,4,10,2,3,12,11] 9 := by
  apply prefix_safe_branch 16 11 [16,17,13,4,10,2,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,13,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,13,4,10,2,3,12] 10 := by
  apply prefix_safe_branch 16 12 [16,17,13,4,10,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,13,4,10,2,3] 11 := by
  apply prefix_safe_branch 16 3 [16,17,13,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,13,4,10,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5,7,6,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,17,13,4,10,2,14,0,1,9,8,5,7,6] (maskVertices 6152) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5,7,6,15] 3 := by
  exact prefix_safe_leaf 16 15 [16,17,13,4,10,2,14,0,1,9,8,5,7,6] (maskVertices 32768) 1 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5,7,6] 4 := by
  apply prefix_safe_branch 16 6 [16,17,13,4,10,2,14,0,1,9,8,5,7] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5,7] 5 := by
  apply prefix_safe_branch 16 7 [16,17,13,4,10,2,14,0,1,9,8,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,17,13,4,10,2,14,0,1,9,8,5] (maskVertices 39112) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8,5] 6 := by
  apply prefix_safe_branch 16 5 [16,17,13,4,10,2,14,0,1,9,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9,8] 7 := by
  apply prefix_safe_branch 16 8 [16,17,13,4,10,2,14,0,1,9] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1,9] 8 := by
  apply prefix_safe_branch 16 9 [16,17,13,4,10,2,14,0,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,13,4,10,2,14,0,1] 9 := by
  apply prefix_safe_branch 16 1 [16,17,13,4,10,2,14,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,13,4,10,2,14,0,1] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,13,4,10,2,14,0,8,5] 8 := by
  exact prefix_safe_leaf 16 5 [16,17,13,4,10,2,14,0,8] (maskVertices 39144) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,17,13,4,10,2,14,0,8,9] 8 := by
  exact prefix_safe_leaf 16 9 [16,17,13,4,10,2,14,0,8] (maskVertices 514) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,17,13,4,10,2,14,0,8] 9 := by
  apply prefix_safe_branch 16 8 [16,17,13,4,10,2,14,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,4,10,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,13,4,10,2,14,0] 10 := by
  apply prefix_safe_branch 16 0 [16,17,13,4,10,2,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,4,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,13,4,10,2,14] 11 := by
  apply prefix_safe_branch 16 14 [16,17,13,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,13,4,10,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

theorem cert_R018_root : PrefixSafe 16 [16,17,13,4,10,2] 12 := by
  apply prefix_safe_branch 16 2 [16,17,13,4,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_23

end OPL181
