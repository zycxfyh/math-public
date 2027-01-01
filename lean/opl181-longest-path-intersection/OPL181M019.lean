import OPL181PrefixSafe
import OPL181M015
import OPL181M018

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,17,13,1,0,8] 10 := by
  exact prefix_safe_leaf 11 8 [11,6,15,17,13,1,0] (maskVertices 87996) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,17,13,1,0,14] 10 := by
  exact prefix_safe_leaf 11 14 [11,6,15,17,13,1,0] (maskVertices 87996) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,17,13,1,0] 11 := by
  apply prefix_safe_branch 11 0 [11,6,15,17,13,1] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,17,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14,2,3] 6 := by
  exact prefix_safe_leaf 11 3 [11,6,15,17,13,1,9,8,0,14,2] (maskVertices 70840) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14,2,10,4] 5 := by
  exact prefix_safe_leaf 11 4 [11,6,15,17,13,1,9,8,0,14,2,10] (maskVertices 176) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14,2,10,12] 5 := by
  exact prefix_safe_leaf 11 12 [11,6,15,17,13,1,9,8,0,14,2,10] (maskVertices 69640) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14,2,10] 6 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,13,1,9,8,0,14,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,13,1,9,8,0,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14,2] 7 := by
  apply prefix_safe_branch 11 2 [11,6,15,17,13,1,9,8,0,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,17,13,1,9,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0,14] 8 := by
  apply prefix_safe_branch 11 14 [11,6,15,17,13,1,9,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,17,13,1,9,8,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,15,17,13,1,9,8,0] 9 := by
  apply prefix_safe_branch 11 0 [11,6,15,17,13,1,9,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,17,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,17,13,1,9,8,5] 9 := by
  exact prefix_safe_leaf 11 5 [11,6,15,17,13,1,9,8] (maskVertices 87229) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,15,17,13,1,9,8] 10 := by
  apply prefix_safe_branch 11 8 [11,6,15,17,13,1,9] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,17,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,17,13,1,9] 11 := by
  apply prefix_safe_branch 11 9 [11,6,15,17,13,1] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,15,17,13,1] 12 := by
  apply prefix_safe_branch 11 1 [11,6,15,17,13] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,15,17,13] 13 := by
  apply prefix_safe_branch 11 13 [11,6,15,17] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact cert_M015_root

private theorem node_16 : PrefixSafe 11 [11,6,15,17,16,3,2] 11 := by
  exact prefix_safe_leaf 11 2 [11,6,15,17,16,3] (maskVertices 30647) 18 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0,1] 6 := by
  exact prefix_safe_leaf 11 1 [11,6,15,17,16,3,12,10,2,14,0] (maskVertices 9138) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0,8,5] 5 := by
  exact prefix_safe_leaf 11 5 [11,6,15,17,16,3,12,10,2,14,0,8] (maskVertices 8882) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0,8,9,1] 4 := by
  exact prefix_safe_leaf 11 1 [11,6,15,17,16,3,12,10,2,14,0,8,9] (maskVertices 8370) 11 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0,8,9] 5 := by
  apply prefix_safe_branch 11 9 [11,6,15,17,16,3,12,10,2,14,0,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,17,16,3,12,10,2,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0,8] 6 := by
  apply prefix_safe_branch 11 8 [11,6,15,17,16,3,12,10,2,14,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,17,16,3,12,10,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14,0] 7 := by
  apply prefix_safe_branch 11 0 [11,6,15,17,16,3,12,10,2,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,17,16,3,12,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2,14] 8 := by
  apply prefix_safe_branch 11 14 [11,6,15,17,16,3,12,10,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,17,16,3,12,10,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 11 [11,6,15,17,16,3,12,10,2] 9 := by
  apply prefix_safe_branch 11 2 [11,6,15,17,16,3,12,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,17,16,3,12,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,6,15,17,16,3,12,10,4] 9 := by
  exact prefix_safe_leaf 11 4 [11,6,15,17,16,3,12,10] (maskVertices 25527) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,6,15,17,16,3,12,10] 10 := by
  apply prefix_safe_branch 11 10 [11,6,15,17,16,3,12] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,17,16,3,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 11 [11,6,15,17,16,3,12] 11 := by
  apply prefix_safe_branch 11 12 [11,6,15,17,16,3] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,17,16,3,12] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 11 [11,6,15,17,16,3] 12 := by
  apply prefix_safe_branch 11 3 [11,6,15,17,16] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 11 [11,6,15,17,16] 13 := by
  apply prefix_safe_branch 11 16 [11,6,15,17] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

theorem cert_M019_root : PrefixSafe 11 [11,6,15,17] 14 := by
  apply prefix_safe_branch 11 17 [11,6,15] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_15
    · subst z
      exact cert_M018_root
    · subst z
      exact node_29

end OPL181
