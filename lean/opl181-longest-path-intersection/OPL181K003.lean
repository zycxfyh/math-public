import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17,14] 2 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17] (maskVertices 16384) 0 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17,15] 2 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17] (maskVertices 32768) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17,16] 2 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17] 3 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,6,11,12,3,2,10,4,13] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,10,4,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4,13] 4 := by
  apply prefix_safe_branch 9 13 [9,1,0,8,5,7,6,11,12,3,2,10,4] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,10,4,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10,4] 5 := by
  apply prefix_safe_branch 9 4 [9,1,0,8,5,7,6,11,12,3,2,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,10,4] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,10] 6 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,7,6,11,12,3,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,14,17,13] 4 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,7,6,11,12,3,2,14,17] (maskVertices 9232) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,14,17,15] 4 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,6,11,12,3,2,14,17] (maskVertices 32768) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,14,17,16] 4 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,7,6,11,12,3,2,14,17] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,14,17] 5 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,6,11,12,3,2,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_8
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2,14] 6 := by
  apply prefix_safe_branch 9 14 [9,1,0,8,5,7,6,11,12,3,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,7,6,11,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,16,17,13] 5 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,7,6,11,12,3,16,17] (maskVertices 25620) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,16,17,14] 5 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,7,6,11,12,3,16,17] (maskVertices 25620) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,16,17,15] 5 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,6,11,12,3,16,17] (maskVertices 32768) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,16,17] 6 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,6,11,12,3,16] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,16,17] →
        v = 13 ∨ v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_14
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3,16] 7 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,7,6,11,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,3] 8 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,7,6,11,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,3,16,17] 4 := by
  exact prefix_safe_leaf 9 17 [9,1,0,8,5,7,6,11,12,10,2,3,16] (maskVertices 188432) 17 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,3,16] 5 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,7,6,11,12,10,2,3] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10,2,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,3] 6 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,7,6,11,12,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10,2,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,14,17,13] 4 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,7,6,11,12,10,2,14,17] (maskVertices 8208) 5 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,14,17,15] 4 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,6,11,12,10,2,14,17] (maskVertices 32768) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,14,17,16] 4 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,7,6,11,12,10,2,14,17] (maskVertices 65544) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,14,17] 5 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,6,11,12,10,2,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_23
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2,14] 6 := by
  apply prefix_safe_branch 9 14 [9,1,0,8,5,7,6,11,12,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10,2,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,7,6,11,12,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10,4] 7 := by
  exact prefix_safe_leaf 9 4 [9,1,0,8,5,7,6,11,12,10] (maskVertices 253980) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_30 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12,10] 8 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,7,6,11,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_28
    · subst z
      exact node_29

private theorem node_31 : PrefixSafe 9 [9,1,0,8,5,7,6,11,12] 9 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,7,6,11] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,7,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_30

theorem cert_K003_root : PrefixSafe 9 [9,1,0,8,5,7,6,11] 10 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,7,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_31

end OPL181
