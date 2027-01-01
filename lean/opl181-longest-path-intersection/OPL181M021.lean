import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,9] 6 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,10,4,7,5,8,0,1] (maskVertices 512) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,13,17,14] 4 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,5,8,0,1,13,17] (maskVertices 16384) 0 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,13,17,15] 4 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,7,5,8,0,1,13,17] (maskVertices 32832) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,13,17,16] 4 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,5,8,0,1,13,17] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,13,17] 5 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,5,8,0,1,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0,1,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_2
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1,13] 6 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,10,4,7,5,8,0,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,1] 7 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,7,5,8,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,14,17,13] 5 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,5,8,0,14,17] (maskVertices 8706) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,14,17,15] 5 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,7,5,8,0,14,17] (maskVertices 32832) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,14,17,16] 5 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,5,8,0,14,17] (maskVertices 65536) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,14,17] 6 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,5,8,0,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_8
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0,14] 7 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,7,5,8,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,0] 8 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,7,5,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0,14,17,13] 3 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,5,8,9,1,0,14,17] (maskVertices 8192) 5 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0,14,17,15] 3 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,7,5,8,9,1,0,14,17] (maskVertices 32832) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0,14,17,16] 3 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,5,8,9,1,0,14,17] (maskVertices 65536) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0,14,17] 4 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,5,8,9,1,0,14] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1,0,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_14
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0,14] 5 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,7,5,8,9,1,0] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,0] 6 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,7,5,8,9,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,13,17,14] 4 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,5,8,9,1,13,17] (maskVertices 16385) 10 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,13,17,15] 4 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,7,5,8,9,1,13,17] (maskVertices 32832) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,13,17,16] 4 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,5,8,9,1,13,17] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,13,17] 5 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,5,8,9,1,13] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_20
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1,13] 6 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,10,4,7,5,8,9,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9,1] 7 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,7,5,8,9] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 11 [11,12,3,2,10,4,7,5,8,9] 8 := by
  apply prefix_safe_branch 11 9 [11,12,3,2,10,4,7,5,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

theorem cert_M021_root : PrefixSafe 11 [11,12,3,2,10,4,7,5,8] 9 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,7,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_26

end OPL181
