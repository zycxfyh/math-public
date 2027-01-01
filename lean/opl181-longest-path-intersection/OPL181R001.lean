import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5,7,6,11] 5 := by
  exact prefix_safe_leaf 16 11 [16,3,2,10,4,13,1,0,8,5,7,6] (maskVertices 6144) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5,7,6,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,13,1,0,8,5,7,6] (maskVertices 180224) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5,7,6] 6 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,4,13,1,0,8,5,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,4,13,1,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5,7] 7 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,4,13,1,0,8,5] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,4,13,1,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5,15] 7 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,13,1,0,8,5] (maskVertices 186560) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,5] 8 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,4,13,1,0,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,4,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8,9] 8 := by
  exact prefix_safe_leaf 16 9 [16,3,2,10,4,13,1,0,8] (maskVertices 512) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,3,2,10,4,13,1,0,8] 9 := by
  apply prefix_safe_branch 16 8 [16,3,2,10,4,13,1,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,10,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,2,10,4,13,1,0,14] 9 := by
  exact prefix_safe_leaf 16 14 [16,3,2,10,4,13,1,0] (maskVertices 187360) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,3,2,10,4,13,1,0] 10 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,4,13,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,4,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6,11,12] 0 := by
  exact prefix_safe_leaf 16 12 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6,11] (maskVertices 4096) 9 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6,11] 1 := by
  apply prefix_safe_branch 16 11 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6] 2 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7] 3 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,4,13,1,9,8,0,14,17,15,5] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,5] 4 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,4,13,1,9,8,0,14,17,15] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15,5] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,6,7] 3 := by
  exact prefix_safe_leaf 16 7 [16,3,2,10,4,13,1,9,8,0,14,17,15,6] (maskVertices 160) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,6,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,3,2,10,4,13,1,9,8,0,14,17,15,6] (maskVertices 6144) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15,6] 4 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,4,13,1,9,8,0,14,17,15] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17,15] 5 := by
  apply prefix_safe_branch 16 15 [16,3,2,10,4,13,1,9,8,0,14,17] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14,17] 6 := by
  apply prefix_safe_branch 16 17 [16,3,2,10,4,13,1,9,8,0,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14,17] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0,14] 7 := by
  apply prefix_safe_branch 16 14 [16,3,2,10,4,13,1,9,8,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,0] 8 := by
  apply prefix_safe_branch 16 0 [16,3,2,10,4,13,1,9,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5,7,6,11] 5 := by
  exact prefix_safe_leaf 16 11 [16,3,2,10,4,13,1,9,8,5,7,6] (maskVertices 6144) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5,7,6,15] 5 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,13,1,9,8,5,7,6] (maskVertices 180225) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5,7,6] 6 := by
  apply prefix_safe_branch 16 6 [16,3,2,10,4,13,1,9,8,5,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5,7] 7 := by
  apply prefix_safe_branch 16 7 [16,3,2,10,4,13,1,9,8,5] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5,15] 7 := by
  exact prefix_safe_leaf 16 15 [16,3,2,10,4,13,1,9,8,5] (maskVertices 186561) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_28 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8,5] 8 := by
  apply prefix_safe_branch 16 5 [16,3,2,10,4,13,1,9,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_26
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 16 [16,3,2,10,4,13,1,9,8] 9 := by
  apply prefix_safe_branch 16 8 [16,3,2,10,4,13,1,9] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,10,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 16 [16,3,2,10,4,13,1,9] 10 := by
  apply prefix_safe_branch 16 9 [16,3,2,10,4,13,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,2,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

theorem cert_R001_root : PrefixSafe 16 [16,3,2,10,4,13,1] 11 := by
  apply prefix_safe_branch 16 1 [16,3,2,10,4,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_30

end OPL181
