import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,9] 8 := by
  exact prefix_safe_leaf 16 9 [16,17,15,6,7,5,8,0,1] (maskVertices 512) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4,10,2,3] 4 := by
  exact prefix_safe_leaf 16 3 [16,17,15,6,7,5,8,0,1,13,4,10,2] (maskVertices 6152) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4,10,2,14] 4 := by
  exact prefix_safe_leaf 16 14 [16,17,15,6,7,5,8,0,1,13,4,10,2] (maskVertices 16384) 17 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4,10,2] 5 := by
  apply prefix_safe_branch 16 2 [16,17,15,6,7,5,8,0,1,13,4,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,15,6,7,5,8,0,1,13,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4,10,12] 5 := by
  exact prefix_safe_leaf 16 12 [16,17,15,6,7,5,8,0,1,13,4,10] (maskVertices 22540) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4,10] 6 := by
  apply prefix_safe_branch 16 10 [16,17,15,6,7,5,8,0,1,13,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,15,6,7,5,8,0,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13,4] 7 := by
  apply prefix_safe_branch 16 4 [16,17,15,6,7,5,8,0,1,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,15,6,7,5,8,0,1,13,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1,13] 8 := by
  apply prefix_safe_branch 16 13 [16,17,15,6,7,5,8,0,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,15,6,7,5,8,0,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,15,6,7,5,8,0,1] 9 := by
  apply prefix_safe_branch 16 1 [16,17,15,6,7,5,8,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,15,6,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,3,12,10] 5 := by
  exact prefix_safe_leaf 16 10 [16,17,15,6,7,5,8,0,14,2,3,12] (maskVertices 9746) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,3,12,11] 5 := by
  exact prefix_safe_leaf 16 11 [16,17,15,6,7,5,8,0,14,2,3,12] (maskVertices 2048) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,3,12] 6 := by
  apply prefix_safe_branch 16 12 [16,17,15,6,7,5,8,0,14,2,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,15,6,7,5,8,0,14,2,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,3] 7 := by
  apply prefix_safe_branch 16 3 [16,17,15,6,7,5,8,0,14,2] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,15,6,7,5,8,0,14,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,10,4] 6 := by
  exact prefix_safe_leaf 16 4 [16,17,15,6,7,5,8,0,14,2,10] (maskVertices 8722) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,10,12] 6 := by
  exact prefix_safe_leaf 16 12 [16,17,15,6,7,5,8,0,14,2,10] (maskVertices 6152) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2,10] 7 := by
  apply prefix_safe_branch 16 10 [16,17,15,6,7,5,8,0,14,2] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,15,6,7,5,8,0,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14,2] 8 := by
  apply prefix_safe_branch 16 2 [16,17,15,6,7,5,8,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,15,6,7,5,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,15,6,7,5,8,0,14] 9 := by
  apply prefix_safe_branch 16 14 [16,17,15,6,7,5,8,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,15,6,7,5,8,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

theorem cert_R027_root : PrefixSafe 16 [16,17,15,6,7,5,8,0] 10 := by
  apply prefix_safe_branch 16 0 [16,17,15,6,7,5,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,15,6,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_18

end OPL181
