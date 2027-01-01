import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,10,4,7,5] 3 := by
  exact prefix_safe_leaf 16 5 [16,17,13,1,9,8,0,14,2,3,12,10,4,7] (maskVertices 34912) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,10,4,7,6] 3 := by
  exact prefix_safe_leaf 16 6 [16,17,13,1,9,8,0,14,2,3,12,10,4,7] (maskVertices 34912) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,10,4,7] 4 := by
  apply prefix_safe_branch 16 7 [16,17,13,1,9,8,0,14,2,3,12,10,4] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,3,12,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,10,4] 5 := by
  apply prefix_safe_branch 16 4 [16,17,13,1,9,8,0,14,2,3,12,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,3,12,10,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,10] 6 := by
  apply prefix_safe_branch 16 10 [16,17,13,1,9,8,0,14,2,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,3,12,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12,11] 6 := by
  exact prefix_safe_leaf 16 11 [16,17,13,1,9,8,0,14,2,3,12] (maskVertices 36080) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3,12] 7 := by
  apply prefix_safe_branch 16 12 [16,17,13,1,9,8,0,14,2,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,3] 8 := by
  apply prefix_safe_branch 16 3 [16,17,13,1,9,8,0,14,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6,11,12] 1 := by
  exact prefix_safe_leaf 16 12 [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6,11] (maskVertices 4104) 9 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6,11] 2 := by
  apply prefix_safe_branch 16 11 [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6] 3 := by
  apply prefix_safe_branch 16 6 [16,17,13,1,9,8,0,14,2,10,4,7,5,15] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,5,15] 4 := by
  apply prefix_safe_branch 16 15 [16,17,13,1,9,8,0,14,2,10,4,7,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,5] 5 := by
  apply prefix_safe_branch 16 5 [16,17,13,1,9,8,0,14,2,10,4,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4,7,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7,6] 5 := by
  exact prefix_safe_leaf 16 6 [16,17,13,1,9,8,0,14,2,10,4,7] (maskVertices 39016) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4,7] 6 := by
  apply prefix_safe_branch 16 7 [16,17,13,1,9,8,0,14,2,10,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,4] 7 := by
  apply prefix_safe_branch 16 4 [16,17,13,1,9,8,0,14,2,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,12,3] 6 := by
  exact prefix_safe_leaf 16 3 [16,17,13,1,9,8,0,14,2,10,12] (maskVertices 8) 2 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,12,11] 6 := by
  exact prefix_safe_leaf 16 11 [16,17,13,1,9,8,0,14,2,10,12] (maskVertices 35056) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10,12] 7 := by
  apply prefix_safe_branch 16 12 [16,17,13,1,9,8,0,14,2,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2,10] 8 := by
  apply prefix_safe_branch 16 10 [16,17,13,1,9,8,0,14,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,13,1,9,8,0,14,2] 9 := by
  apply prefix_safe_branch 16 2 [16,17,13,1,9,8,0,14] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,1,9,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,13,1,9,8,0,14] 10 := by
  apply prefix_safe_branch 16 14 [16,17,13,1,9,8,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,13,1,9,8,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

theorem cert_R016_root : PrefixSafe 16 [16,17,13,1,9,8,0] 11 := by
  apply prefix_safe_branch 16 0 [16,17,13,1,9,8] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

end OPL181
