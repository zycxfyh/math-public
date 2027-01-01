import OPL181PrefixSafe
import OPL181K011
import OPL181K014

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,13,4,7,6,11,12] 10 := by
  exact prefix_safe_leaf 9 12 [9,1,13,4,7,6,11] (maskVertices 251181) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,13,4,7,6,11] 11 := by
  apply prefix_safe_branch 9 11 [9,1,13,4,7,6] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,4,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_1

private theorem node_3 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,2] 6 := by
  exact prefix_safe_leaf 9 2 [9,1,13,4,7,6,15,5,8,0,14] (maskVertices 203788) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,2] 3 := by
  exact prefix_safe_leaf 9 2 [9,1,13,4,7,6,15,5,8,0,14,17,16,3] (maskVertices 7172) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12,10] 2 := by
  exact prefix_safe_leaf 9 10 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12] (maskVertices 1028) 9 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12,11] 2 := by
  exact prefix_safe_leaf 9 11 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12] (maskVertices 2048) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12] 3 := by
  apply prefix_safe_branch 9 12 [9,1,13,4,7,6,15,5,8,0,14,17,16,3] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0,14,17,16,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16,3] 4 := by
  apply prefix_safe_branch 9 3 [9,1,13,4,7,6,15,5,8,0,14,17,16] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0,14,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17,16] 5 := by
  apply prefix_safe_branch 9 16 [9,1,13,4,7,6,15,5,8,0,14,17] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14,17] 6 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,7,6,15,5,8,0,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0,14,17] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0,14] 7 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,7,6,15,5,8,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8,0] 8 := by
  apply prefix_safe_branch 9 0 [9,1,13,4,7,6,15,5,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,13,4,7,6,15,5,8] 9 := by
  apply prefix_safe_branch 9 8 [9,1,13,4,7,6,15,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,13,4,7,6,15,5,8] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,13,4,7,6,15,5] 10 := by
  apply prefix_safe_branch 9 5 [9,1,13,4,7,6,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,4,7,6,15,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 9 [9,1,13,4,7,6,15,17,14,0] 8 := by
  exact prefix_safe_leaf 9 0 [9,1,13,4,7,6,15,17,14] (maskVertices 289) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 9 [9,1,13,4,7,6,15,17,14,2] 8 := by
  exact prefix_safe_leaf 9 2 [9,1,13,4,7,6,15,17,14] (maskVertices 72716) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,1,13,4,7,6,15,17,14] 9 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,7,6,15,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,7,6,15,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,13,4,7,6,15,17,16] 9 := by
  exact prefix_safe_leaf 9 16 [9,1,13,4,7,6,15,17] (maskVertices 89389) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,13,4,7,6,15,17] 10 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,7,6,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,7,6,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,13,4,7,6,15] 11 := by
  apply prefix_safe_branch 9 15 [9,1,13,4,7,6] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,4,7,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,13,4,7,6] 12 := by
  apply prefix_safe_branch 9 6 [9,1,13,4,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,13,4,7] 13 := by
  apply prefix_safe_branch 9 7 [9,1,13,4] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K011_root
    · subst z
      exact node_21

theorem cert_K017_root : PrefixSafe 9 [9,1,13,4] 14 := by
  apply prefix_safe_branch 9 4 [9,1,13] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact cert_K014_root

end OPL181
