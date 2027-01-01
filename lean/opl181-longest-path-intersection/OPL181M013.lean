import OPL181PrefixSafe
import OPL181M011

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,8,0,1,9] 10 := by
  exact prefix_safe_leaf 11 9 [11,6,15,5,8,0,1] (maskVertices 512) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,7] 8 := by
  exact prefix_safe_leaf 11 7 [11,6,15,5,8,0,1,13,4] (maskVertices 128) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,3,12] 5 := by
  exact prefix_safe_leaf 11 12 [11,6,15,5,8,0,1,13,4,10,2,3] (maskVertices 4096) 2 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,3,16] 5 := by
  exact prefix_safe_leaf 11 16 [11,6,15,5,8,0,1,13,4,10,2,3] (maskVertices 212992) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,3] 6 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,8,0,1,13,4,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,14,17,16,3] 3 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,8,0,1,13,4,10,2,14,17,16] (maskVertices 4104) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,14,17,16] 4 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,8,0,1,13,4,10,2,14,17] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10,2,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,14,17] 5 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,8,0,1,13,4,10,2,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10,2,14,17] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2,14] 6 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,8,0,1,13,4,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10,2,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,2] 7 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,8,0,1,13,4,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10,12] 7 := by
  exact prefix_safe_leaf 11 12 [11,6,15,5,8,0,1,13,4,10] (maskVertices 217100) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4,10] 8 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,8,0,1,13,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,5,8,0,1,13,4] 9 := by
  apply prefix_safe_branch 11 4 [11,6,15,5,8,0,1,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,5,8,0,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17,14,2,3] 6 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,8,0,1,13,17,14,2] (maskVertices 70808) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17,14,2,10] 6 := by
  exact prefix_safe_leaf 11 10 [11,6,15,5,8,0,1,13,17,14,2] (maskVertices 70808) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17,14,2] 7 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,8,0,1,13,17,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,8,0,1,13,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17,14] 8 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,8,0,1,13,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,8,0,1,13,17,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17,16] 8 := by
  exact prefix_safe_leaf 11 16 [11,6,15,5,8,0,1,13,17] (maskVertices 87196) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 11 [11,6,15,5,8,0,1,13,17] 9 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,8,0,1,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,8,0,1,13,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,6,15,5,8,0,1,13] 10 := by
  apply prefix_safe_branch 11 13 [11,6,15,5,8,0,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,5,8,0,1,13] →
        v = 4 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,5,8,0,1] 11 := by
  apply prefix_safe_branch 11 1 [11,6,15,5,8,0] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_20

theorem cert_M013_root : PrefixSafe 11 [11,6,15,5,8,0] 12 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,8] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact cert_M011_root

end OPL181
