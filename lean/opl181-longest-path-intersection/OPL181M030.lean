import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,10,2,14,0,1,9] 10 := by
  exact prefix_safe_leaf 11 9 [11,12,10,2,14,0,1] (maskVertices 238584) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,10,2,14,0,1,13] 10 := by
  exact prefix_safe_leaf 11 13 [11,12,10,2,14,0,1] (maskVertices 238584) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,10,2,14,0,1] 11 := by
  apply prefix_safe_branch 11 1 [11,12,10,2,14,0] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,10,2,14,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,4,13,1] 6 := by
  exact prefix_safe_leaf 11 1 [11,12,10,2,14,0,8,5,7,4,13] (maskVertices 514) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,4,13,17] 6 := by
  exact prefix_safe_leaf 11 17 [11,12,10,2,14,0,8,5,7,4,13] (maskVertices 229448) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,4,13] 7 := by
  apply prefix_safe_branch 11 13 [11,12,10,2,14,0,8,5,7,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,4] 8 := by
  apply prefix_safe_branch 11 4 [11,12,10,2,14,0,8,5,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7,4] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,6,15,17,13] 5 := by
  exact prefix_safe_leaf 11 13 [11,12,10,2,14,0,8,5,7,6,15,17] (maskVertices 8722) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,6,15,17,16] 5 := by
  exact prefix_safe_leaf 11 16 [11,12,10,2,14,0,8,5,7,6,15,17] (maskVertices 65544) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,6,15,17] 6 := by
  apply prefix_safe_branch 11 17 [11,12,10,2,14,0,8,5,7,6,15] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7,6,15,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,6,15] 7 := by
  apply prefix_safe_branch 11 15 [11,12,10,2,14,0,8,5,7,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7,6,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7,6] 8 := by
  apply prefix_safe_branch 11 6 [11,12,10,2,14,0,8,5,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7,6] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,10,2,14,0,8,5,7] 9 := by
  apply prefix_safe_branch 11 7 [11,12,10,2,14,0,8,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,10,2,14,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,12,10,2,14,0,8,5,15] 9 := by
  exact prefix_safe_leaf 11 15 [11,12,10,2,14,0,8,5] (maskVertices 238298) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,12,10,2,14,0,8,5] 10 := by
  apply prefix_safe_branch 11 5 [11,12,10,2,14,0,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,10,2,14,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,4,7,5] 5 := by
  exact prefix_safe_leaf 11 5 [11,12,10,2,14,0,8,9,1,13,4,7] (maskVertices 229480) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,4,7,6] 5 := by
  exact prefix_safe_leaf 11 6 [11,12,10,2,14,0,8,9,1,13,4,7] (maskVertices 229480) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,4,7] 6 := by
  apply prefix_safe_branch 11 7 [11,12,10,2,14,0,8,9,1,13,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,10,2,14,0,8,9,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,4] 7 := by
  apply prefix_safe_branch 11 4 [11,12,10,2,14,0,8,9,1,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,10,2,14,0,8,9,1,13,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,17,15] 6 := by
  exact prefix_safe_leaf 11 15 [11,12,10,2,14,0,8,9,1,13,17] (maskVertices 33008) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,17,16] 6 := by
  exact prefix_safe_leaf 11 16 [11,12,10,2,14,0,8,9,1,13,17] (maskVertices 65544) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13,17] 7 := by
  apply prefix_safe_branch 11 17 [11,12,10,2,14,0,8,9,1,13] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,10,2,14,0,8,9,1,13,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1,13] 8 := by
  apply prefix_safe_branch 11 13 [11,12,10,2,14,0,8,9,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,10,2,14,0,8,9,1,13] →
        v = 4 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,10,2,14,0,8,9,1] 9 := by
  apply prefix_safe_branch 11 1 [11,12,10,2,14,0,8,9] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,10,2,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,10,2,14,0,8,9] 10 := by
  apply prefix_safe_branch 11 9 [11,12,10,2,14,0,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,10,2,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 11 [11,12,10,2,14,0,8] 11 := by
  apply prefix_safe_branch 11 8 [11,12,10,2,14,0] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,10,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_25

theorem cert_M030_root : PrefixSafe 11 [11,12,10,2,14,0] 12 := by
  apply prefix_safe_branch 11 0 [11,12,10,2,14] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_26

end OPL181
