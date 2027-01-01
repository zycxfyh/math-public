import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,13,4,7,5,8,0,1] 9 := by
  exact prefix_safe_leaf 16 1 [16,17,13,4,7,5,8,0] (maskVertices 514) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2,3] 7 := by
  exact prefix_safe_leaf 16 3 [16,17,13,4,7,5,8,0,14,2] (maskVertices 40008) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2,10,12,3] 5 := by
  exact prefix_safe_leaf 16 3 [16,17,13,4,7,5,8,0,14,2,10,12] (maskVertices 8) 2 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2,10,12,11] 5 := by
  exact prefix_safe_leaf 16 11 [16,17,13,4,7,5,8,0,14,2,10,12] (maskVertices 34880) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2,10,12] 6 := by
  apply prefix_safe_branch 16 12 [16,17,13,4,7,5,8,0,14,2,10] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,4,7,5,8,0,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2,10] 7 := by
  apply prefix_safe_branch 16 10 [16,17,13,4,7,5,8,0,14,2] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,4,7,5,8,0,14,2,10] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14,2] 8 := by
  apply prefix_safe_branch 16 2 [16,17,13,4,7,5,8,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,4,7,5,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,13,4,7,5,8,0,14] 9 := by
  apply prefix_safe_branch 16 14 [16,17,13,4,7,5,8,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,13,4,7,5,8,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,13,4,7,5,8,0] 10 := by
  apply prefix_safe_branch 16 0 [16,17,13,4,7,5,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,4,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2,3] 5 := by
  exact prefix_safe_leaf 16 3 [16,17,13,4,7,5,8,9,1,0,14,2] (maskVertices 40008) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2,10,12,3] 3 := by
  exact prefix_safe_leaf 16 3 [16,17,13,4,7,5,8,9,1,0,14,2,10,12] (maskVertices 8) 2 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2,10,12,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,17,13,4,7,5,8,9,1,0,14,2,10,12] (maskVertices 34880) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2,10,12] 4 := by
  apply prefix_safe_branch 16 12 [16,17,13,4,7,5,8,9,1,0,14,2,10] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1,0,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2,10] 5 := by
  apply prefix_safe_branch 16 10 [16,17,13,4,7,5,8,9,1,0,14,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1,0,14,2,10] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14,2] 6 := by
  apply prefix_safe_branch 16 2 [16,17,13,4,7,5,8,9,1,0,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0,14] 7 := by
  apply prefix_safe_branch 16 14 [16,17,13,4,7,5,8,9,1,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1,0] 8 := by
  apply prefix_safe_branch 16 0 [16,17,13,4,7,5,8,9,1] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,13,4,7,5,8,9,1] 9 := by
  apply prefix_safe_branch 16 1 [16,17,13,4,7,5,8,9] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,13,4,7,5,8,9,1] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,13,4,7,5,8,9] 10 := by
  apply prefix_safe_branch 16 9 [16,17,13,4,7,5,8] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,13,4,7,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,13,4,7,5,8] 11 := by
  apply prefix_safe_branch 16 8 [16,17,13,4,7,5] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12,3,2,10] 5 := by
  exact prefix_safe_leaf 16 10 [16,17,13,4,7,5,15,6,11,12,3,2] (maskVertices 1024) 2 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12,3,2,14] 5 := by
  exact prefix_safe_leaf 16 14 [16,17,13,4,7,5,15,6,11,12,3,2] (maskVertices 17155) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12,3,2] 6 := by
  apply prefix_safe_branch 16 2 [16,17,13,4,7,5,15,6,11,12,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,4,7,5,15,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12,3] 7 := by
  apply prefix_safe_branch 16 3 [16,17,13,4,7,5,15,6,11,12] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,13,4,7,5,15,6,11,12,3] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12,10] 7 := by
  exact prefix_safe_leaf 16 10 [16,17,13,4,7,5,15,6,11,12] (maskVertices 18191) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11,12] 8 := by
  apply prefix_safe_branch 16 12 [16,17,13,4,7,5,15,6,11] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,4,7,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,17,13,4,7,5,15,6,11] 9 := by
  apply prefix_safe_branch 16 11 [16,17,13,4,7,5,15,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 16 [16,17,13,4,7,5,15,6] 10 := by
  apply prefix_safe_branch 16 6 [16,17,13,4,7,5,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

private theorem node_29 : PrefixSafe 16 [16,17,13,4,7,5,15] 11 := by
  apply prefix_safe_branch 16 15 [16,17,13,4,7,5] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,13,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

theorem cert_R017_root : PrefixSafe 16 [16,17,13,4,7,5] 12 := by
  apply prefix_safe_branch 16 5 [16,17,13,4,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_29

end OPL181
