import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1,9] 4 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,10,4,7,6,15,5,8,0,1] (maskVertices 512) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17,14] 2 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17] (maskVertices 16384) 0 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17] 3 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,6,15,5,8,0,1,13] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0,1,13,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1,13] 4 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,10,4,7,6,15,5,8,0,1] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,1] 5 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,7,6,15,5,8,0] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,14,17,13] 3 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,6,15,5,8,0,14,17] (maskVertices 8706) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,14,17,16] 3 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,6,15,5,8,0,14,17] (maskVertices 65536) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,14,17] 4 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,6,15,5,8,0,14] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0,14,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0,14] 5 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,7,6,15,5,8,0] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,0] 6 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,7,6,15,5,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17,13] 1 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17] (maskVertices 8192) 5 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17,16] 1 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17] (maskVertices 65536) 26 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17] 2 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14] 3 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,7,6,15,5,8,9,1,0] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,0] 4 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,7,6,15,5,8,9,1] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17,14] 2 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17] (maskVertices 16385) 10 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17] 3 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,6,15,5,8,9,1,13] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1,13,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1,13] 4 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,10,4,7,6,15,5,8,9,1] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9,1] 5 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,7,6,15,5,8,9] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8,9] 6 := by
  apply prefix_safe_branch 11 9 [11,12,3,2,10,4,7,6,15,5,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5,8] 7 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,7,6,15,5] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,5] 8 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,7,6,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,17,13] 7 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,6,15,17] (maskVertices 25379) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,17,14] 7 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,6,15,17] (maskVertices 25379) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_27 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,17,16] 7 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,6,15,17] (maskVertices 65536) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_28 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15,17] 8 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,6,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_25
    · subst z
      exact node_26
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 11 [11,12,3,2,10,4,7,6,15] 9 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,7,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,7,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_28

theorem cert_M022_root : PrefixSafe 11 [11,12,3,2,10,4,7,6] 10 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,10,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,10,4,7,6] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

end OPL181
