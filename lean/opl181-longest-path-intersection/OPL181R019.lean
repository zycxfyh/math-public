import OPL181PrefixSafe
import OPL181R016

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,13,1,0,8,5,7,4,10,2] 7 := by
  exact prefix_safe_leaf 16 2 [16,17,13,1,0,8,5,7,4,10] (maskVertices 55372) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,13,1,0,8,5,7,4,10,12] 7 := by
  exact prefix_safe_leaf 16 12 [16,17,13,1,0,8,5,7,4,10] (maskVertices 55372) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,13,1,0,8,5,7,4,10] 8 := by
  apply prefix_safe_branch 16 10 [16,17,13,1,0,8,5,7,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,1,0,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,13,1,0,8,5,7,4] 9 := by
  apply prefix_safe_branch 16 4 [16,17,13,1,0,8,5,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,13,1,0,8,5,7,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,17,13,1,0,8,5,7,6,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,17,13,1,0,8,5,7,6] (maskVertices 23580) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,13,1,0,8,5,7,6,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,17,13,1,0,8,5,7,6] (maskVertices 32768) 1 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,17,13,1,0,8,5,7,6] 9 := by
  apply prefix_safe_branch 16 6 [16,17,13,1,0,8,5,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,1,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,13,1,0,8,5,7] 10 := by
  apply prefix_safe_branch 16 7 [16,17,13,1,0,8,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,1,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,13,1,0,8,5,15] 10 := by
  exact prefix_safe_leaf 16 15 [16,17,13,1,0,8,5] (maskVertices 56540) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,17,13,1,0,8,5] 11 := by
  apply prefix_safe_branch 16 5 [16,17,13,1,0,8] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,13,1,0,8,9] 11 := by
  exact prefix_safe_leaf 16 9 [16,17,13,1,0,8] (maskVertices 512) 18 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,13,1,0,8] 12 := by
  apply prefix_safe_branch 16 8 [16,17,13,1,0] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,13,1,0,14] 12 := by
  exact prefix_safe_leaf 16 14 [16,17,13,1,0] (maskVertices 57340) 32 12
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 16 [16,17,13,1,0] 13 := by
  apply prefix_safe_branch 16 0 [16,17,13,1] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,13,1,9,8,5,7,4,10,2] 7 := by
  exact prefix_safe_leaf 16 2 [16,17,13,1,9,8,5,7,4,10] (maskVertices 55373) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,17,13,1,9,8,5,7,4,10,12] 7 := by
  exact prefix_safe_leaf 16 12 [16,17,13,1,9,8,5,7,4,10] (maskVertices 55373) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 16 [16,17,13,1,9,8,5,7,4,10] 8 := by
  apply prefix_safe_branch 16 10 [16,17,13,1,9,8,5,7,4] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,13,1,9,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,13,1,9,8,5,7,4] 9 := by
  apply prefix_safe_branch 16 4 [16,17,13,1,9,8,5,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,13,1,9,8,5,7,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,13,1,9,8,5,7,6,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,17,13,1,9,8,5,7,6] (maskVertices 23581) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,17,13,1,9,8,5,7,6,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,17,13,1,9,8,5,7,6] (maskVertices 32768) 1 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,17,13,1,9,8,5,7,6] 9 := by
  apply prefix_safe_branch 16 6 [16,17,13,1,9,8,5,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,13,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,13,1,9,8,5,7] 10 := by
  apply prefix_safe_branch 16 7 [16,17,13,1,9,8,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,13,1,9,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,17,13,1,9,8,5,15] 10 := by
  exact prefix_safe_leaf 16 15 [16,17,13,1,9,8,5] (maskVertices 56541) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 16 [16,17,13,1,9,8,5] 11 := by
  apply prefix_safe_branch 16 5 [16,17,13,1,9,8] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,13,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,13,1,9,8] 12 := by
  apply prefix_safe_branch 16 8 [16,17,13,1,9] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,13,1,9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R016_root
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 16 [16,17,13,1,9] 13 := by
  apply prefix_safe_branch 16 9 [16,17,13,1] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

theorem cert_R019_root : PrefixSafe 16 [16,17,13,1] 14 := by
  apply prefix_safe_branch 16 1 [16,17,13] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_26

end OPL181
