import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1,9,8,5,7] 3 := by
  exact prefix_safe_leaf 11 7 [11,12,3,2,10,4,13,17,14,0,1,9,8,5] (maskVertices 32960) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1,9,8,5,15] 3 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,13,17,14,0,1,9,8,5] (maskVertices 32960) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1,9,8,5] 4 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,13,17,14,0,1,9,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1,9,8] 5 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,13,17,14,0,1,9] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1,9] 6 := by
  apply prefix_safe_branch 11 9 [11,12,3,2,10,4,13,17,14,0,1] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,1] 7 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,13,17,14,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0,1] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,8,5] 6 := by
  exact prefix_safe_leaf 11 5 [11,12,3,2,10,4,13,17,14,0,8] (maskVertices 32992) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,8,9] 6 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,10,4,13,17,14,0,8] (maskVertices 514) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0,8] 7 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,13,17,14,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14,0] 8 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,13,17,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,12,3,2,10,4,13,17,14] 9 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,13,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,13,17,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,5] 8 := by
  exact prefix_safe_leaf 11 5 [11,12,3,2,10,4,13,17,15] (maskVertices 17379) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5,8,0,1] 3 := by
  exact prefix_safe_leaf 11 1 [11,12,3,2,10,4,13,17,15,6,7,5,8,0] (maskVertices 514) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5,8,0,14] 3 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,13,17,15,6,7,5,8,0] (maskVertices 16384) 17 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5,8,0] 4 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,13,17,15,6,7,5,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15,6,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5,8,9] 4 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,10,4,13,17,15,6,7,5,8] (maskVertices 16899) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5,8] 5 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,13,17,15,6,7,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7,5] 6 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,13,17,15,6,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15,6,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6,7] 7 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,10,4,13,17,15,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15,6,7] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15,6] 8 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,10,4,13,17,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15,6] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,12,3,2,10,4,13,17,15] 9 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,12,3,2,10,4,13,17,16] 9 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,13,17] (maskVertices 65536) 26 9
    (by decide) (by decide) (by decide) (by decide)

theorem cert_M024_root : PrefixSafe 11 [11,12,3,2,10,4,13,17] 10 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_11
    · subst z
      exact node_21
    · subst z
      exact node_22

end OPL181
