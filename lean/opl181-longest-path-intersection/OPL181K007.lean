import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,8] 8 := by
  exact prefix_safe_leaf 9 8 [9,1,0,14,17,13,4,7,5] (maskVertices 256) 10 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11,12,3,2] 3 := by
  exact prefix_safe_leaf 9 2 [9,1,0,14,17,13,4,7,5,15,6,11,12,3] (maskVertices 1028) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11,12,3,16] 3 := by
  exact prefix_safe_leaf 9 16 [9,1,0,14,17,13,4,7,5,15,6,11,12,3] (maskVertices 65536) 26 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11,12,3] 4 := by
  apply prefix_safe_branch 9 3 [9,1,0,14,17,13,4,7,5,15,6,11,12] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5,15,6,11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11,12,10] 4 := by
  exact prefix_safe_leaf 9 10 [9,1,0,14,17,13,4,7,5,15,6,11,12] (maskVertices 66572) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11,12] 5 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,13,4,7,5,15,6,11] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6,11] 6 := by
  apply prefix_safe_branch 9 11 [9,1,0,14,17,13,4,7,5,15,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15,6] 7 := by
  apply prefix_safe_branch 9 6 [9,1,0,14,17,13,4,7,5,15] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5,15] 8 := by
  apply prefix_safe_branch 9 15 [9,1,0,14,17,13,4,7,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,0,14,17,13,4,7,5] 9 := by
  apply prefix_safe_branch 9 5 [9,1,0,14,17,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,0,14,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,0,14,17,13,4,7,6,11] 8 := by
  exact prefix_safe_leaf 9 11 [9,1,0,14,17,13,4,7,6] (maskVertices 72716) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,1,0,14,17,13,4,7,6,15] 8 := by
  exact prefix_safe_leaf 9 15 [9,1,0,14,17,13,4,7,6] (maskVertices 33056) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 9 [9,1,0,14,17,13,4,7,6] 9 := by
  apply prefix_safe_branch 9 6 [9,1,0,14,17,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,0,14,17,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,0,14,17,13,4,7] 10 := by
  apply prefix_safe_branch 9 7 [9,1,0,14,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,0,14,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2,3,12,11,6] 5 := by
  exact prefix_safe_leaf 9 6 [9,1,0,14,17,13,4,10,2,3,12,11] (maskVertices 33248) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2,3,12,11] 6 := by
  apply prefix_safe_branch 9 11 [9,1,0,14,17,13,4,10,2,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,14,17,13,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2,3,12] 7 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,13,4,10,2,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,13,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2,3,16] 7 := by
  exact prefix_safe_leaf 9 16 [9,1,0,14,17,13,4,10,2,3] (maskVertices 65536) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2,3] 8 := by
  apply prefix_safe_branch 9 3 [9,1,0,14,17,13,4,10,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,14,17,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,0,14,17,13,4,10,2] 9 := by
  apply prefix_safe_branch 9 2 [9,1,0,14,17,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,14,17,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,0,14,17,13,4,10,12,3] 8 := by
  exact prefix_safe_leaf 9 3 [9,1,0,14,17,13,4,10,12] (maskVertices 65548) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 9 [9,1,0,14,17,13,4,10,12,11] 8 := by
  exact prefix_safe_leaf 9 11 [9,1,0,14,17,13,4,10,12] (maskVertices 35296) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 9 [9,1,0,14,17,13,4,10,12] 9 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,13,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 9 [9,1,0,14,17,13,4,10] 10 := by
  apply prefix_safe_branch 9 10 [9,1,0,14,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,14,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 9 [9,1,0,14,17,13,4] 11 := by
  apply prefix_safe_branch 9 4 [9,1,0,14,17,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,14,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_24

theorem cert_K007_root : PrefixSafe 9 [9,1,0,14,17,13] 12 := by
  apply prefix_safe_branch 9 13 [9,1,0,14,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,1,0,14,17,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

end OPL181
