import OPL181PrefixSafe
import OPL181M014
import OPL181M013
import OPL181M012
import OPL181M019

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,2] 8 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,8,9,1,0,14] (maskVertices 210076) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,7] 5 := by
  exact prefix_safe_leaf 11 7 [11,6,15,5,8,9,1,0,14,17,13,4] (maskVertices 128) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3,12] 2 := by
  exact prefix_safe_leaf 11 12 [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3] (maskVertices 4096) 2 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3] 3 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,8,9,1,0,14,17,13,4,10,2] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10,2] 4 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,8,9,1,0,14,17,13,4,10] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10,12] 4 := by
  exact prefix_safe_leaf 11 12 [11,6,15,5,8,9,1,0,14,17,13,4,10] (maskVertices 69644) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4,10] 5 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,8,9,1,0,14,17,13,4] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13,4] 6 := by
  apply prefix_safe_branch 11 4 [11,6,15,5,8,9,1,0,14,17,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,13] 7 := by
  apply prefix_safe_branch 11 13 [11,6,15,5,8,9,1,0,14,17] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,16,3] 6 := by
  exact prefix_safe_leaf 11 3 [11,6,15,5,8,9,1,0,14,17,16] (maskVertices 13468) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17,16] 7 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,8,9,1,0,14,17] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14,17] 8 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,8,9,1,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,5,8,9,1,0,14] 9 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,8,9,1,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,8,9,1,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,5,8,9,1,0] 10 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,8,9,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,15,5,8,9,1] 11 := by
  apply prefix_safe_branch 11 1 [11,6,15,5,8,9] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,5,8,9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact cert_M012_root

private theorem node_17 : PrefixSafe 11 [11,6,15,5,8,9] 12 := by
  apply prefix_safe_branch 11 9 [11,6,15,5,8] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,5,8] 13 := by
  apply prefix_safe_branch 11 8 [11,6,15,5] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M013_root
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,5] 14 := by
  apply prefix_safe_branch 11 5 [11,6,15] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M014_root
    · subst z
      exact node_18

theorem cert_M020_root : PrefixSafe 11 [11,6,15] 15 := by
  apply prefix_safe_branch 11 15 [11,6] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact cert_M019_root

end OPL181
