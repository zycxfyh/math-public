import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,3,2,10,4,7,5,8,0,1] (maskVertices 512) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1,13,17,14] 5 := by
  exact prefix_safe_leaf 16 14 [16,3,2,10,4,7,5,8,0,1,13,17] (maskVertices 16384) 0 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1,13,17,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,7,5,8,0,1,13,17] (maskVertices 38976) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1,13,17] 6 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,4,7,5,8,0,1,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0,1,13,17] →
        v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1,13] 7 := by
  apply prefix_safe_branch 16 13 [16,3,2,10,4,7,5,8,0,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,2,10,4,7,5,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,14,17,13] 6 := by
  exact prefix_safe_leaf 16 13 [16,3,2,10,4,7,5,8,0,14,17] (maskVertices 8706) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,14,17,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,7,5,8,0,14,17] (maskVertices 38976) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,14,17] 7 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,4,7,5,8,0,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0,14,17] →
        v = 13 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0,14] 8 := by
  apply prefix_safe_branch 16 14 [16,3,2,10,4,7,5,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,2,10,4,7,5,8,0] 9 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,4,7,5,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,4,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,0,14,17,13] 4 := by
  exact prefix_safe_leaf 16 13 [16,3,2,10,4,7,5,8,9,1,0,14,17] (maskVertices 8192) 5 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,0,14,17,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,7,5,8,9,1,0,14,17] (maskVertices 38976) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,0,14,17] 5 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,4,7,5,8,9,1,0,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1,0,14,17] →
        v = 13 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,0,14] 6 := by
  apply prefix_safe_branch 16 14 [16,3,2,10,4,7,5,8,9,1,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,0] 7 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,4,7,5,8,9,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,13,17,14] 5 := by
  exact prefix_safe_leaf 16 14 [16,3,2,10,4,7,5,8,9,1,13,17] (maskVertices 16385) 10 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,13,17,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,7,5,8,9,1,13,17] (maskVertices 38976) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,13,17] 6 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,4,7,5,8,9,1,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1,13,17] →
        v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1,13] 7 := by
  apply prefix_safe_branch 16 13 [16,3,2,10,4,7,5,8,9,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,2,10,4,7,5,8,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,2,10,4,7,5,8,9] 9 := by
  apply prefix_safe_branch 16 9 [16,3,2,10,4,7,5,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,2,10,4,7,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,2,10,4,7,5,8] 10 := by
  apply prefix_safe_branch 16 8 [16,3,2,10,4,7,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,10,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,2,10,4,7,5,15,6] 9 := by
  exact prefix_safe_leaf 16 6 [16,3,2,10,4,7,5,15] (maskVertices 6208) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 16 [16,3,2,10,4,7,5,15,17] 9 := by
  exact prefix_safe_leaf 16 17 [16,3,2,10,4,7,5,15] (maskVertices 156419) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 16 [16,3,2,10,4,7,5,15] 10 := by
  apply prefix_safe_branch 16 15 [16,3,2,10,4,7,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,2,10,4,7,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,2,10,4,7,5] 11 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,4,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 16 [16,3,2,10,4,7,6,11] 10 := by
  exact prefix_safe_leaf 16 11 [16,3,2,10,4,7,6] (maskVertices 6144) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_29 : PrefixSafe 16 [16,3,2,10,4,7,6,15] 10 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,7,6] (maskVertices 189219) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_30 : PrefixSafe 16 [16,3,2,10,4,7,6] 11 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,4,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_28
    · subst z
      exact node_29

theorem cert_R002_root : PrefixSafe 16 [16,3,2,10,4,7] 12 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,4] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_27
    · subst z
      exact node_30

end OPL181
