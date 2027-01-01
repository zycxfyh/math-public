import OPL181PrefixSafe
import OPL181R019
import OPL181R017
import OPL181R018

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,13,4,7,6,11] 11 := by
  exact prefix_safe_leaf 16 11 [16,17,13,4,7,6] (maskVertices 57135) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,13,4,7,6,15,5,8,0,1] 7 := by
  exact prefix_safe_leaf 16 1 [16,17,13,4,7,6,15,5,8,0] (maskVertices 514) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,13,4,7,6,15,5,8,0,14] 7 := by
  exact prefix_safe_leaf 16 14 [16,17,13,4,7,6,15,5,8,0] (maskVertices 23564) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,17,13,4,7,6,15,5,8,0] 8 := by
  apply prefix_safe_branch 16 0 [16,17,13,4,7,6,15,5,8] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,4,7,6,15,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,13,4,7,6,15,5,8,9] 8 := by
  exact prefix_safe_leaf 16 9 [16,17,13,4,7,6,15,5,8] (maskVertices 24079) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,13,4,7,6,15,5,8] 9 := by
  apply prefix_safe_branch 16 8 [16,17,13,4,7,6,15,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,4,7,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,13,4,7,6,15,5] 10 := by
  apply prefix_safe_branch 16 5 [16,17,13,4,7,6,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,4,7,6,15,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,13,4,7,6,15] 11 := by
  apply prefix_safe_branch 16 15 [16,17,13,4,7,6] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,13,4,7,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,13,4,7,6] 12 := by
  apply prefix_safe_branch 16 6 [16,17,13,4,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,13,4,7] 13 := by
  apply prefix_safe_branch 16 7 [16,17,13,4] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R017_root
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14,0,1] 7 := by
  exact prefix_safe_leaf 16 1 [16,17,13,4,10,12,3,2,14,0] (maskVertices 35810) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14,0,8,5] 6 := by
  exact prefix_safe_leaf 16 5 [16,17,13,4,10,12,3,2,14,0,8] (maskVertices 35040) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14,0,8,9] 6 := by
  exact prefix_safe_leaf 16 9 [16,17,13,4,10,12,3,2,14,0,8] (maskVertices 514) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14,0,8] 7 := by
  apply prefix_safe_branch 16 8 [16,17,13,4,10,12,3,2,14,0] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,4,10,12,3,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14,0] 8 := by
  apply prefix_safe_branch 16 0 [16,17,13,4,10,12,3,2,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,4,10,12,3,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,13,4,10,12,3,2,14] 9 := by
  apply prefix_safe_branch 16 14 [16,17,13,4,10,12,3,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,13,4,10,12,3,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,13,4,10,12,3,2] 10 := by
  apply prefix_safe_branch 16 2 [16,17,13,4,10,12,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,13,4,10,12,3,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,13,4,10,12,3] 11 := by
  apply prefix_safe_branch 16 3 [16,17,13,4,10,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,13,4,10,12,3] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,13,4,10,12,11,6] 10 := by
  exact prefix_safe_leaf 16 6 [16,17,13,4,10,12,11] (maskVertices 50159) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,17,13,4,10,12,11] 11 := by
  apply prefix_safe_branch 16 11 [16,17,13,4,10,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,13,4,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,13,4,10,12] 12 := by
  apply prefix_safe_branch 16 12 [16,17,13,4,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,13,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,13,4,10] 13 := by
  apply prefix_safe_branch 16 10 [16,17,13,4] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R018_root
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,13,4] 14 := by
  apply prefix_safe_branch 16 4 [16,17,13] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_22

theorem cert_R029_root : PrefixSafe 16 [16,17,13] 15 := by
  apply prefix_safe_branch 16 13 [16,17] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R019_root
    · subst z
      exact node_23

end OPL181
