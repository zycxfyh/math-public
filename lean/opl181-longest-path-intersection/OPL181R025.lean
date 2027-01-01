import OPL181PrefixSafe
import OPL181R024

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,14,2,10,4,7,5,8] 9 := by
  exact prefix_safe_leaf 16 8 [16,17,14,2,10,4,7,5] (maskVertices 8963) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,14,2,10,4,7,5,15] 9 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,10,4,7,5] (maskVertices 38984) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,14,2,10,4,7,5] 10 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,10,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,14,2,10,4,7,6,11] 9 := by
  exact prefix_safe_leaf 16 11 [16,17,14,2,10,4,7,6] (maskVertices 6152) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,17,14,2,10,4,7,6,15] 9 := by
  exact prefix_safe_leaf 16 15 [16,17,14,2,10,4,7,6] (maskVertices 41763) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,14,2,10,4,7,6] 10 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,10,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,10,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 16 [16,17,14,2,10,4,7] 11 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,10,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,14,2,10,4] 12 := by
  apply prefix_safe_branch 16 4 [16,17,14,2,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact cert_R024_root

private theorem node_9 : PrefixSafe 16 [16,17,14,2,10,12,3] 11 := by
  exact prefix_safe_leaf 16 3 [16,17,14,2,10,12] (maskVertices 8) 2 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,17,14,2,10,12,11,6,7] 9 := by
  exact prefix_safe_leaf 16 7 [16,17,14,2,10,12,11,6] (maskVertices 41907) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7,4,13,1,0] 3 := by
  exact prefix_safe_leaf 16 0 [16,17,14,2,10,12,11,6,15,5,7,4,13,1] (maskVertices 769) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7,4,13,1,9] 3 := by
  exact prefix_safe_leaf 16 9 [16,17,14,2,10,12,11,6,15,5,7,4,13,1] (maskVertices 769) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7,4,13,1] 4 := by
  apply prefix_safe_branch 16 1 [16,17,14,2,10,12,11,6,15,5,7,4,13] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15,5,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7,4,13] 5 := by
  apply prefix_safe_branch 16 13 [16,17,14,2,10,12,11,6,15,5,7,4] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15,5,7,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7,4] 6 := by
  apply prefix_safe_branch 16 4 [16,17,14,2,10,12,11,6,15,5,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15,5,7,4] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,7] 7 := by
  apply prefix_safe_branch 16 7 [16,17,14,2,10,12,11,6,15,5] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15,5,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5,8] 7 := by
  exact prefix_safe_leaf 16 8 [16,17,14,2,10,12,11,6,15,5] (maskVertices 9107) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15,5] 8 := by
  apply prefix_safe_branch 16 5 [16,17,14,2,10,12,11,6,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,14,2,10,12,11,6,15] 9 := by
  apply prefix_safe_branch 16 15 [16,17,14,2,10,12,11,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,14,2,10,12,11,6,15] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 16 [16,17,14,2,10,12,11,6] 10 := by
  apply prefix_safe_branch 16 6 [16,17,14,2,10,12,11] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,14,2,10,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,14,2,10,12,11] 11 := by
  apply prefix_safe_branch 16 11 [16,17,14,2,10,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,14,2,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 16 [16,17,14,2,10,12] 12 := by
  apply prefix_safe_branch 16 12 [16,17,14,2,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_21

theorem cert_R025_root : PrefixSafe 16 [16,17,14,2,10] 13 := by
  apply prefix_safe_branch 16 10 [16,17,14,2] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_22

end OPL181
