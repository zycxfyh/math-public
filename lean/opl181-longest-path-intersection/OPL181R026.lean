import OPL181PrefixSafe
import OPL181R020
import OPL181R022

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5,8] 8 := by
  exact prefix_safe_leaf 16 8 [16,17,14,0,1,13,4,7,5] (maskVertices 768) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5,15,6,11,12] 5 := by
  exact prefix_safe_leaf 16 12 [16,17,14,0,1,13,4,7,5,15,6,11] (maskVertices 5132) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5,15,6,11] 6 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,1,13,4,7,5,15,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,1,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5,15,6] 7 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,1,13,4,7,5,15] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,1,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5,15] 8 := by
  apply prefix_safe_branch 16 15 [16,17,14,0,1,13,4,7,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,0,1,13,4,7,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 16 [16,17,14,0,1,13,4,7,5] 9 := by
  apply prefix_safe_branch 16 5 [16,17,14,0,1,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,0,1,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,14,0,1,13,4,7,6,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,17,14,0,1,13,4,7,6] (maskVertices 7180) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,17,14,0,1,13,4,7,6,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,17,14,0,1,13,4,7,6] (maskVertices 33568) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 16 [16,17,14,0,1,13,4,7,6] 9 := by
  apply prefix_safe_branch 16 6 [16,17,14,0,1,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,0,1,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,14,0,1,13,4,7] 10 := by
  apply prefix_safe_branch 16 7 [16,17,14,0,1,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,0,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,14,0,1,13,4,10,2,3,12,11,6] 5 := by
  exact prefix_safe_leaf 16 6 [16,17,14,0,1,13,4,10,2,3,12,11] (maskVertices 33760) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,14,0,1,13,4,10,2,3,12,11] 6 := by
  apply prefix_safe_branch 16 11 [16,17,14,0,1,13,4,10,2,3,12] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,0,1,13,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,14,0,1,13,4,10,2,3,12] 7 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,1,13,4,10,2,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,1,13,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,0,1,13,4,10,2,3] 8 := by
  apply prefix_safe_branch 16 3 [16,17,14,0,1,13,4,10,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,14,0,1,13,4,10,2,3] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,14,0,1,13,4,10,2] 9 := by
  apply prefix_safe_branch 16 2 [16,17,14,0,1,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,14,0,1,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,14,0,1,13,4,10,12,3] 8 := by
  exact prefix_safe_leaf 16 3 [16,17,14,0,1,13,4,10,12] (maskVertices 12) 9 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,17,14,0,1,13,4,10,12,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,17,14,0,1,13,4,10,12] (maskVertices 35808) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,17,14,0,1,13,4,10,12] 9 := by
  apply prefix_safe_branch 16 12 [16,17,14,0,1,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,0,1,13,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,14,0,1,13,4,10] 10 := by
  apply prefix_safe_branch 16 10 [16,17,14,0,1,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,0,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,14,0,1,13,4] 11 := by
  apply prefix_safe_branch 16 4 [16,17,14,0,1,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,0,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,14,0,1,13] 12 := by
  apply prefix_safe_branch 16 13 [16,17,14,0,1] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,14,0,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,14,0,1] 13 := by
  apply prefix_safe_branch 16 1 [16,17,14,0] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,14,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R020_root
    · subst z
      exact node_21

theorem cert_R026_root : PrefixSafe 16 [16,17,14,0] 14 := by
  apply prefix_safe_branch 16 0 [16,17,14] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact cert_R022_root

end OPL181
