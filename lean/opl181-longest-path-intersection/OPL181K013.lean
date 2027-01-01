import OPL181PrefixSafe
import OPL181K012

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6,11] 2 := by
  exact prefix_safe_leaf 9 11 [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6] (maskVertices 6144) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6,15] 2 := by
  exact prefix_safe_leaf 9 15 [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6] (maskVertices 32768) 1 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6] 3 := by
  apply prefix_safe_branch 9 6 [9,1,13,4,10,2,3,16,17,14,0,8,5,7] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5,7] 4 := by
  apply prefix_safe_branch 9 7 [9,1,13,4,10,2,3,16,17,14,0,8,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5,15] 4 := by
  exact prefix_safe_leaf 9 15 [9,1,13,4,10,2,3,16,17,14,0,8,5] (maskVertices 39104) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8,5] 5 := by
  apply prefix_safe_branch 9 5 [9,1,13,4,10,2,3,16,17,14,0,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0,8] 6 := by
  apply prefix_safe_branch 9 8 [9,1,13,4,10,2,3,16,17,14,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14,0,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14,0] 7 := by
  apply prefix_safe_branch 9 0 [9,1,13,4,10,2,3,16,17,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,14] 8 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,10,2,3,16,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17,15] 8 := by
  exact prefix_safe_leaf 9 15 [9,1,13,4,10,2,3,16,17] (maskVertices 55777) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 9 [9,1,13,4,10,2,3,16,17] 9 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,10,2,3,16] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,10,2,3,16,17] →
        v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,13,4,10,2,3,16] 10 := by
  apply prefix_safe_branch 9 16 [9,1,13,4,10,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,4,10,2,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,13,4,10,2,3] 11 := by
  apply prefix_safe_branch 9 3 [9,1,13,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K012_root
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,13,4,10,2,14,0,8,5] 8 := by
  exact prefix_safe_leaf 9 5 [9,1,13,4,10,2,14,0,8] (maskVertices 235752) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,13,4,10,2,14,0,8] 9 := by
  apply prefix_safe_branch 9 8 [9,1,13,4,10,2,14,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,13,4,10,2,14,0,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,13,4,10,2,14,0] 10 := by
  apply prefix_safe_branch 9 0 [9,1,13,4,10,2,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,13,4,10,2,14,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,13,4,10,2,14,17,15,5] 8 := by
  exact prefix_safe_leaf 9 5 [9,1,13,4,10,2,14,17,15] (maskVertices 72169) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 9 [9,1,13,4,10,2,14,17,15,6,7] 7 := by
  exact prefix_safe_leaf 9 7 [9,1,13,4,10,2,14,17,15,6] (maskVertices 417) 11 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,13,4,10,2,14,17,15,6,11] 7 := by
  exact prefix_safe_leaf 9 11 [9,1,13,4,10,2,14,17,15,6] (maskVertices 71688) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,1,13,4,10,2,14,17,15,6] 8 := by
  apply prefix_safe_branch 9 6 [9,1,13,4,10,2,14,17,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,13,4,10,2,14,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,13,4,10,2,14,17,15] 9 := by
  apply prefix_safe_branch 9 15 [9,1,13,4,10,2,14,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,4,10,2,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,13,4,10,2,14,17,16,3,12,11,6] 5 := by
  exact prefix_safe_leaf 9 6 [9,1,13,4,10,2,14,17,16,3,12,11] (maskVertices 33249) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 9 [9,1,13,4,10,2,14,17,16,3,12,11] 6 := by
  apply prefix_safe_branch 9 11 [9,1,13,4,10,2,14,17,16,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,4,10,2,14,17,16,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 9 [9,1,13,4,10,2,14,17,16,3,12] 7 := by
  apply prefix_safe_branch 9 12 [9,1,13,4,10,2,14,17,16,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,4,10,2,14,17,16,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 9 [9,1,13,4,10,2,14,17,16,3] 8 := by
  apply prefix_safe_branch 9 3 [9,1,13,4,10,2,14,17,16] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,4,10,2,14,17,16,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 9 [9,1,13,4,10,2,14,17,16] 9 := by
  apply prefix_safe_branch 9 16 [9,1,13,4,10,2,14,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,4,10,2,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 9 [9,1,13,4,10,2,14,17] 10 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,10,2,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,10,2,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 9 [9,1,13,4,10,2,14] 11 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_27

theorem cert_K013_root : PrefixSafe 9 [9,1,13,4,10,2] 12 := by
  apply prefix_safe_branch 9 2 [9,1,13,4,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,13,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_28

end OPL181
