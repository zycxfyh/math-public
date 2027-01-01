import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17,15] 1 := by
  exact prefix_safe_leaf 9 15 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17] (maskVertices 32768) 9 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17,16] 1 := by
  exact prefix_safe_leaf 9 16 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17] (maskVertices 65536) 26 1
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17] 2 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14] 3 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,10,2,3,12,11,6,7,5,8,0] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,8,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8,0] 4 := by
  apply prefix_safe_branch 9 0 [9,1,13,4,10,2,3,12,11,6,7,5,8] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,8] 5 := by
  apply prefix_safe_branch 9 8 [9,1,13,4,10,2,3,12,11,6,7,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,8] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,15,17,14] 3 := by
  exact prefix_safe_leaf 9 14 [9,1,13,4,10,2,3,12,11,6,7,5,15,17] (maskVertices 16641) 10 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,15,17,16] 3 := by
  exact prefix_safe_leaf 9 16 [9,1,13,4,10,2,3,12,11,6,7,5,15,17] (maskVertices 65536) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,15,17] 4 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,10,2,3,12,11,6,7,5,15] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5,15] 5 := by
  apply prefix_safe_branch 9 15 [9,1,13,4,10,2,3,12,11,6,7,5] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7,5] 6 := by
  apply prefix_safe_branch 9 5 [9,1,13,4,10,2,3,12,11,6,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,7] 7 := by
  apply prefix_safe_branch 9 7 [9,1,13,4,10,2,3,12,11,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,7] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,5,7] 5 := by
  exact prefix_safe_leaf 9 7 [9,1,13,4,10,2,3,12,11,6,15,5] (maskVertices 128) 0 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,5,8] 5 := by
  exact prefix_safe_leaf 9 8 [9,1,13,4,10,2,3,12,11,6,15,5] (maskVertices 213249) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,5] 6 := by
  apply prefix_safe_branch 9 5 [9,1,13,4,10,2,3,12,11,6,15] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,17,14] 5 := by
  exact prefix_safe_leaf 9 14 [9,1,13,4,10,2,3,12,11,6,15,17] (maskVertices 16801) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,17,16] 5 := by
  exact prefix_safe_leaf 9 16 [9,1,13,4,10,2,3,12,11,6,15,17] (maskVertices 65536) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15,17] 6 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,10,2,3,12,11,6,15] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6,15] 7 := by
  apply prefix_safe_branch 9 15 [9,1,13,4,10,2,3,12,11,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11,6] 8 := by
  apply prefix_safe_branch 9 6 [9,1,13,4,10,2,3,12,11] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,13,4,10,2,3,12,11] 9 := by
  apply prefix_safe_branch 9 11 [9,1,13,4,10,2,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

theorem cert_K012_root : PrefixSafe 9 [9,1,13,4,10,2,3,12] 10 := by
  apply prefix_safe_branch 9 12 [9,1,13,4,10,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

end OPL181
