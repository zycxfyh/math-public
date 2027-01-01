import OPL181PrefixSafe
import OPL181M010
import OPL181M009

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,7,4,13,17,14,0] 8 := by
  exact prefix_safe_leaf 11 0 [11,6,15,5,7,4,13,17,14] (maskVertices 771) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,7,4,13,17,14,2,3] 7 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,7,4,13,17,14,2] (maskVertices 70664) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,7,4,13,17,14,2,10] 7 := by
  exact prefix_safe_leaf 11 10 [11,6,15,5,7,4,13,17,14,2] (maskVertices 70664) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,6,15,5,7,4,13,17,14,2] 8 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,7,4,13,17,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,7,4,13,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,15,5,7,4,13,17,14] 9 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,13,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,2,10] 6 := by
  exact prefix_safe_leaf 11 10 [11,6,15,5,7,4,13,17,16,3,2] (maskVertices 5120) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,2,14] 6 := by
  exact prefix_safe_leaf 11 14 [11,6,15,5,7,4,13,17,16,3,2] (maskVertices 17155) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,2] 7 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,7,4,13,17,16,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,1] 2 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0] (maskVertices 770) 18 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8,9,1] 0 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8,9] (maskVertices 2) 3 0
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8,9] 1 := by
  apply prefix_safe_branch 11 9 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8] 0
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8] 2 := by
  apply prefix_safe_branch 11 8 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0] 1
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0,8] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0] 3 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,7,4,13,17,16,3,12,10,2,14] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2,14] 4 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,13,17,16,3,12,10,2] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10,2] 5 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,7,4,13,17,16,3,12,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12,10] 6 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,7,4,13,17,16,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12,10] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3,12] 7 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,7,4,13,17,16,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3,12] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16,3] 8 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,7,4,13,17,16] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,5,7,4,13,17,16] 9 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,7,4,13,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,7,4,13,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,15,5,7,4,13,17] 10 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,7,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,7,4,13,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,5,7,4,13] 11 := by
  apply prefix_safe_branch 11 13 [11,6,15,5,7,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M009_root
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,15,5,7,4] 12 := by
  apply prefix_safe_branch 11 4 [11,6,15,5,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M010_root
    · subst z
      exact node_21

theorem cert_M014_root : PrefixSafe 11 [11,6,15,5,7] 13 := by
  apply prefix_safe_branch 11 7 [11,6,15,5] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,6,15,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

end OPL181
