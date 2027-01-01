import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,7,6,11,12] 3 := by
  exact prefix_safe_leaf 16 12 [16,17,14,2,10,4,13,1,0,8,5,7,6,11] (maskVertices 4104) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,7,6,11] 4 := by
  apply prefix_safe_branch 16 11 [16,17,14,2,10,4,13,1,0,8,5,7,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_1

private theorem node_3 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,7,6,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,10,4,13,1,0,8,5,7,6] (maskVertices 32768) 1 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,7,6] 5 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,10,4,13,1,0,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,7] 6 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,10,4,13,1,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,15,6,7] 4 := by
  exact prefix_safe_leaf 16 7 [16,17,14,2,10,4,13,1,0,8,5,15,6] (maskVertices 128) 11 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,15,6,11,12] 3 := by
  exact prefix_safe_leaf 16 12 [16,17,14,2,10,4,13,1,0,8,5,15,6,11] (maskVertices 4104) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,15,6,11] 4 := by
  apply prefix_safe_branch 16 11 [16,17,14,2,10,4,13,1,0,8,5,15,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,15,6] 5 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,10,4,13,1,0,8,5,15] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5,15] 6 := by
  apply prefix_safe_branch 16 15 [16,17,14,2,10,4,13,1,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,5] 7 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,10,4,13,1,0,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,17,14,2,10,4,13,1,0,8] (maskVertices 512) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0,8] 8 := by
  apply prefix_safe_branch 16 8 [16,17,14,2,10,4,13,1,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,2,10,4,13,1,0] 9 := by
  apply prefix_safe_branch 16 0 [16,17,14,2,10,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,14,2,10,4,13,1,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,0] 7 := by
  exact prefix_safe_leaf 16 0 [16,17,14,2,10,4,13,1,9,8] (maskVertices 1) 3 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,7,6,11,12] 3 := by
  exact prefix_safe_leaf 16 12 [16,17,14,2,10,4,13,1,9,8,5,7,6,11] (maskVertices 4104) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,7,6,11] 4 := by
  apply prefix_safe_branch 16 11 [16,17,14,2,10,4,13,1,9,8,5,7,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9,8,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,7,6,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,10,4,13,1,9,8,5,7,6] (maskVertices 32768) 1 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,7,6] 5 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,10,4,13,1,9,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,7] 6 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,10,4,13,1,9,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,10,4,13,1,9,8,5] (maskVertices 39112) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8,5] 7 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,10,4,13,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9,8] 8 := by
  apply prefix_safe_branch 16 8 [16,17,14,2,10,4,13,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,17,14,2,10,4,13,1,9] 9 := by
  apply prefix_safe_branch 16 9 [16,17,14,2,10,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,14,2,10,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,14,2,10,4,13,1] 10 := by
  apply prefix_safe_branch 16 1 [16,17,14,2,10,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,14,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_24

theorem cert_R024_root : PrefixSafe 16 [16,17,14,2,10,4,13] 11 := by
  apply prefix_safe_branch 16 13 [16,17,14,2,10,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,14,2,10,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

end OPL181
