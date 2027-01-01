import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,7,5,15,17,14,0,1,9] 8 := by
  exact prefix_safe_leaf 11 9 [11,6,7,5,15,17,14,0,1] (maskVertices 768) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,7,5,15,17,14,0,1,13] 8 := by
  exact prefix_safe_leaf 11 13 [11,6,7,5,15,17,14,0,1] (maskVertices 78876) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,7,5,15,17,14,0,1] 9 := by
  apply prefix_safe_branch 11 1 [11,6,7,5,15,17,14,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,7,5,15,17,14,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3,12] 1 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3] (maskVertices 4096) 2 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3,16] 1 := by
  exact prefix_safe_leaf 11 16 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3] (maskVertices 65536) 26 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3] 2 := by
  apply prefix_safe_branch 11 3 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2] 3 := by
  apply prefix_safe_branch 11 2 [11,6,7,5,15,17,14,0,8,9,1,13,4,10] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3,2] 1 := by
  exact prefix_safe_leaf 11 2 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3] (maskVertices 4) 9 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3,16] 1 := by
  exact prefix_safe_leaf 11 16 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3] (maskVertices 65536) 26 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3] 2 := by
  apply prefix_safe_branch 11 3 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12] 3 := by
  apply prefix_safe_branch 11 12 [11,6,7,5,15,17,14,0,8,9,1,13,4,10] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4,10,12] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4,10] 4 := by
  apply prefix_safe_branch 11 10 [11,6,7,5,15,17,14,0,8,9,1,13,4] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13,4] 5 := by
  apply prefix_safe_branch 11 4 [11,6,7,5,15,17,14,0,8,9,1,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1,13] 6 := by
  apply prefix_safe_branch 11 13 [11,6,7,5,15,17,14,0,8,9,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9,1] 7 := by
  apply prefix_safe_branch 11 1 [11,6,7,5,15,17,14,0,8,9] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8,9] 8 := by
  apply prefix_safe_branch 11 9 [11,6,7,5,15,17,14,0,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,7,5,15,17,14,0,8] 9 := by
  apply prefix_safe_branch 11 8 [11,6,7,5,15,17,14,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,7,5,15,17,14,0,8] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,7,5,15,17,14,0] 10 := by
  apply prefix_safe_branch 11 0 [11,6,7,5,15,17,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,7,5,15,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,7,5,15,17,14,2,3,12] 8 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,15,17,14,2,3] (maskVertices 14099) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,6,7,5,15,17,14,2,3,16] 8 := by
  exact prefix_safe_leaf 11 16 [11,6,7,5,15,17,14,2,3] (maskVertices 65536) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,6,7,5,15,17,14,2,3] 9 := by
  apply prefix_safe_branch 11 3 [11,6,7,5,15,17,14,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,5,15,17,14,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,7,5,15,17,14,2,10,4] 8 := by
  exact prefix_safe_leaf 11 4 [11,6,7,5,15,17,14,2,10] (maskVertices 8979) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,6,7,5,15,17,14,2,10,12] 8 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,15,17,14,2,10] (maskVertices 69640) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 11 [11,6,7,5,15,17,14,2,10] 9 := by
  apply prefix_safe_branch 11 10 [11,6,7,5,15,17,14,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,7,5,15,17,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 11 [11,6,7,5,15,17,14,2] 10 := by
  apply prefix_safe_branch 11 2 [11,6,7,5,15,17,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,5,15,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_24

theorem cert_M005_root : PrefixSafe 11 [11,6,7,5,15,17,14] 11 := by
  apply prefix_safe_branch 11 14 [11,6,7,5,15,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,5,15,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_25

end OPL181
