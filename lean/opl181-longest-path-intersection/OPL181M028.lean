import OPL181PrefixSafe
import OPL181M027

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,16,17,14,0,1,9,8,5,7] 6 := by
  exact prefix_safe_leaf 11 7 [11,12,3,16,17,14,0,1,9,8,5] (maskVertices 42196) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,16,17,14,0,1,9,8,5,15] 6 := by
  exact prefix_safe_leaf 11 15 [11,12,3,16,17,14,0,1,9,8,5] (maskVertices 42196) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,16,17,14,0,1,9,8,5] 7 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,14,0,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,16,17,14,0,1,9,8] 8 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,0,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,16,17,14,0,1,9] 9 := by
  apply prefix_safe_branch 11 9 [11,12,3,16,17,14,0,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,16,17,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,16,17,14,0,1,13] 9 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,14,0,1] (maskVertices 42996) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,12,3,16,17,14,0,1] 10 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,14,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,14,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,7,4,10] 6 := by
  exact prefix_safe_leaf 11 10 [11,12,3,16,17,14,0,8,5,7,4] (maskVertices 1028) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,7,4,13] 6 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,14,0,8,5,7,4] (maskVertices 8706) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,7,4] 7 := by
  apply prefix_safe_branch 11 4 [11,12,3,16,17,14,0,8,5,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,7,6] 7 := by
  exact prefix_safe_leaf 11 6 [11,12,3,16,17,14,0,8,5,7] (maskVertices 32832) 9 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,7] 8 := by
  apply prefix_safe_branch 11 7 [11,12,3,16,17,14,0,8,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15,6,7,4,10] 4 := by
  exact prefix_safe_leaf 11 10 [11,12,3,16,17,14,0,8,5,15,6,7,4] (maskVertices 1028) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15,6,7,4,13] 4 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,14,0,8,5,15,6,7,4] (maskVertices 8706) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15,6,7,4] 5 := by
  apply prefix_safe_branch 11 4 [11,12,3,16,17,14,0,8,5,15,6,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,15,6,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15,6,7] 6 := by
  apply prefix_safe_branch 11 7 [11,12,3,16,17,14,0,8,5,15,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,15,6,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15,6] 7 := by
  apply prefix_safe_branch 11 6 [11,12,3,16,17,14,0,8,5,15] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,15,6] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5,15] 8 := by
  apply prefix_safe_branch 11 15 [11,12,3,16,17,14,0,8,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,16,17,14,0,8,5] 9 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,14,0,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,14,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9,1,13,4,7] 5 := by
  exact prefix_safe_leaf 11 7 [11,12,3,16,17,14,0,8,9,1,13,4] (maskVertices 32992) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9,1,13,4,10] 5 := by
  exact prefix_safe_leaf 11 10 [11,12,3,16,17,14,0,8,9,1,13,4] (maskVertices 1028) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9,1,13,4] 6 := by
  apply prefix_safe_branch 11 4 [11,12,3,16,17,14,0,8,9,1,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,16,17,14,0,8,9,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9,1,13] 7 := by
  apply prefix_safe_branch 11 13 [11,12,3,16,17,14,0,8,9,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,16,17,14,0,8,9,1,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9,1] 8 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,14,0,8,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,16,17,14,0,8,9] 9 := by
  apply prefix_safe_branch 11 9 [11,12,3,16,17,14,0,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,16,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 11 [11,12,3,16,17,14,0,8] 10 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,14,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 11 [11,12,3,16,17,14,0] 11 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,14] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 11 [11,12,3,16,17,14,2] 11 := by
  apply prefix_safe_branch 11 2 [11,12,3,16,17,14] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,12,3,16,17,14,2] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact cert_M027_root

theorem cert_M028_root : PrefixSafe 11 [11,12,3,16,17,14] 12 := by
  apply prefix_safe_branch 11 14 [11,12,3,16,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,16,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_27
    · subst z
      exact node_28

end OPL181
