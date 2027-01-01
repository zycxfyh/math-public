import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,2,3,12,11,6] 2 := by
  exact prefix_safe_leaf 16 6 [16,17,14,0,1,9,8,5,7,4,10,2,3,12,11] (maskVertices 32832) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,2,3,12,11] 3 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,1,9,8,5,7,4,10,2,3,12] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_1

private theorem node_3 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,2,3,12] 4 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,1,9,8,5,7,4,10,2,3] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,2,3] 5 := by
  apply prefix_safe_branch 16 3 [16,17,14,0,1,9,8,5,7,4,10,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,2] 6 := by
  apply prefix_safe_branch 16 2 [16,17,14,0,1,9,8,5,7,4,10] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,12,3] 5 := by
  exact prefix_safe_leaf 16 3 [16,17,14,0,1,9,8,5,7,4,10,12] (maskVertices 12) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,12,11] 5 := by
  exact prefix_safe_leaf 16 11 [16,17,14,0,1,9,8,5,7,4,10,12] (maskVertices 34880) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10,12] 6 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,1,9,8,5,7,4,10] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,10] 7 := by
  apply prefix_safe_branch 16 10 [16,17,14,0,1,9,8,5,7,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4,13] 7 := by
  exact prefix_safe_leaf 16 13 [16,17,14,0,1,9,8,5,7,4] (maskVertices 8192) 5 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,4] 8 := by
  apply prefix_safe_branch 16 4 [16,17,14,0,1,9,8,5,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,6,11,12] 6 := by
  exact prefix_safe_leaf 16 12 [16,17,14,0,1,9,8,5,7,6,11] (maskVertices 13340) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,6,11] 7 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,1,9,8,5,7,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,6,15] 7 := by
  exact prefix_safe_leaf 16 15 [16,17,14,0,1,9,8,5,7,6] (maskVertices 32768) 1 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7,6] 8 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,1,9,8,5,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,14,0,1,9,8,5,7] 9 := by
  apply prefix_safe_branch 16 7 [16,17,14,0,1,9,8,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,0,1,9,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7,4,10,2] 4 := by
  exact prefix_safe_leaf 16 2 [16,17,14,0,1,9,8,5,15,6,7,4,10] (maskVertices 6156) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7,4,10,12] 4 := by
  exact prefix_safe_leaf 16 12 [16,17,14,0,1,9,8,5,15,6,7,4,10] (maskVertices 6156) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7,4,10] 5 := by
  apply prefix_safe_branch 16 10 [16,17,14,0,1,9,8,5,15,6,7,4] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15,6,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7,4,13] 5 := by
  exact prefix_safe_leaf 16 13 [16,17,14,0,1,9,8,5,15,6,7,4] (maskVertices 8192) 5 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7,4] 6 := by
  apply prefix_safe_branch 16 4 [16,17,14,0,1,9,8,5,15,6,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15,6,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,7] 7 := by
  apply prefix_safe_branch 16 7 [16,17,14,0,1,9,8,5,15,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15,6,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,11,12] 6 := by
  exact prefix_safe_leaf 16 12 [16,17,14,0,1,9,8,5,15,6,11] (maskVertices 13468) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6,11] 7 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,1,9,8,5,15,6] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15,6] 8 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,1,9,8,5,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 16 [16,17,14,0,1,9,8,5,15] 9 := by
  apply prefix_safe_branch 16 15 [16,17,14,0,1,9,8,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,0,1,9,8,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 16 [16,17,14,0,1,9,8,5] 10 := by
  apply prefix_safe_branch 16 5 [16,17,14,0,1,9,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 16 [16,17,14,0,1,9,8] 11 := by
  apply prefix_safe_branch 16 8 [16,17,14,0,1,9] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

theorem cert_R020_root : PrefixSafe 16 [16,17,14,0,1,9] 12 := by
  apply prefix_safe_branch 16 9 [16,17,14,0,1] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

end OPL181
