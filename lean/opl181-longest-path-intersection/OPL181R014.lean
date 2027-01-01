import OPL181PrefixSafe
import OPL181R006
import OPL181R007
import OPL181R008
import OPL181R011

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,7,4] 5 := by
  exact prefix_safe_leaf 16 4 [16,3,12,10,2,14,0,1,9,8,5,7] (maskVertices 174160) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,7,6,11] 4 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,0,1,9,8,5,7,6] (maskVertices 2048) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,7,6,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,0,1,9,8,5,7,6] (maskVertices 172048) 17 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,7,6] 5 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,0,1,9,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,0,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,7] 6 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,0,1,9,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,0,1,9,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,0,1,9,8,5] (maskVertices 174288) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8,5] 7 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,0,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9,8] 8 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,0,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,12,10,2,14,0,1,9] 9 := by
  apply prefix_safe_branch 16 9 [16,3,12,10,2,14,0,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,10,2,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,12,10,2,14,0,1,13] 9 := by
  exact prefix_safe_leaf 16 13 [16,3,12,10,2,14,0,1] (maskVertices 175088) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,3,12,10,2,14,0,1] 10 := by
  apply prefix_safe_branch 16 1 [16,3,12,10,2,14,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,10,2,14,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,12,10,2,14,0] 11 := by
  apply prefix_safe_branch 16 0 [16,3,12,10,2,14] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact cert_R006_root

private theorem node_13 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,5,8,0] 5 := by
  exact prefix_safe_leaf 16 0 [16,3,12,10,2,14,17,13,4,7,5,8] (maskVertices 515) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,5,8,9] 5 := by
  exact prefix_safe_leaf 16 9 [16,3,12,10,2,14,17,13,4,7,5,8] (maskVertices 515) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,5,8] 6 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,17,13,4,7,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,5,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,17,13,4,7,5] (maskVertices 34880) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,5] 7 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,17,13,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,11] 6 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,17,13,4,7,6] (maskVertices 2048) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,15,5,8,0] 3 := by
  exact prefix_safe_leaf 16 0 [16,3,12,10,2,14,17,13,4,7,6,15,5,8] (maskVertices 515) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,15,5,8,9] 3 := by
  exact prefix_safe_leaf 16 9 [16,3,12,10,2,14,17,13,4,7,6,15,5,8] (maskVertices 515) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,15,5,8] 4 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,17,13,4,7,6,15,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,15,5] 5 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,17,13,4,7,6,15] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,6,15,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6,15] 6 := by
  apply prefix_safe_branch 16 15 [16,3,12,10,2,14,17,13,4,7,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7,6] 7 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,17,13,4,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4,7] 8 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,17,13,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 16 [16,3,12,10,2,14,17,13,4] 9 := by
  apply prefix_safe_branch 16 4 [16,3,12,10,2,14,17,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,10,2,14,17,13,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,12,10,2,14,17,13] 10 := by
  apply prefix_safe_branch 16 13 [16,3,12,10,2,14,17] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,10,2,14,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R007_root
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 16 [16,3,12,10,2,14,17] 11 := by
  apply prefix_safe_branch 16 17 [16,3,12,10,2,14] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,10,2,14,17] →
        v = 13 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_27
    · subst z
      exact cert_R008_root

private theorem node_29 : PrefixSafe 16 [16,3,12,10,2,14] 12 := by
  apply prefix_safe_branch 16 14 [16,3,12,10,2] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 16 [16,3,12,10,2] 13 := by
  apply prefix_safe_branch 16 2 [16,3,12,10] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,3,12,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

theorem cert_R014_root : PrefixSafe 16 [16,3,12,10] 14 := by
  apply prefix_safe_branch 16 10 [16,3,12] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,3,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_30
    · subst z
      exact cert_R011_root

end OPL181
