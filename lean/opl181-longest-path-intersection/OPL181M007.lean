import OPL181PrefixSafe
import OPL181M001

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,7,4,10,2,3,12] 10 := by
  exact prefix_safe_leaf 11 12 [11,6,7,4,10,2,3] (maskVertices 4096) 2 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,7,4,10,2,3,16,17] 9 := by
  exact prefix_safe_leaf 11 17 [11,6,7,4,10,2,3,16] (maskVertices 189219) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,7,4,10,2,3,16] 10 := by
  apply prefix_safe_branch 11 16 [11,6,7,4,10,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,7,4,10,2,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,7,4,10,2,3] 11 := by
  apply prefix_safe_branch 11 3 [11,6,7,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 11 [11,6,7,4,10,2,14,0] 10 := by
  exact prefix_safe_leaf 11 0 [11,6,7,4,10,2,14] (maskVertices 242475) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,7,4,10,2,14,17,13] 9 := by
  exact prefix_safe_leaf 11 13 [11,6,7,4,10,2,14,17] (maskVertices 41763) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,6,7,4,10,2,14,17,15] 9 := by
  exact prefix_safe_leaf 11 15 [11,6,7,4,10,2,14,17] (maskVertices 41763) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,6,7,4,10,2,14,17,16] 9 := by
  exact prefix_safe_leaf 11 16 [11,6,7,4,10,2,14,17] (maskVertices 69640) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,6,7,4,10,2,14,17] 10 := by
  apply prefix_safe_branch 11 17 [11,6,7,4,10,2,14] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,4,10,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_6
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,7,4,10,2,14] 11 := by
  apply prefix_safe_branch 11 14 [11,6,7,4,10,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,4,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,7,4,10,2] 12 := by
  apply prefix_safe_branch 11 2 [11,6,7,4,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14,0] 8 := by
  exact prefix_safe_leaf 11 0 [11,6,7,4,10,12,3,2,14] (maskVertices 238371) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14,17,13] 7 := by
  exact prefix_safe_leaf 11 13 [11,6,7,4,10,12,3,2,14,17] (maskVertices 41763) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14,17,15] 7 := by
  exact prefix_safe_leaf 11 15 [11,6,7,4,10,12,3,2,14,17] (maskVertices 41763) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14,17,16] 7 := by
  exact prefix_safe_leaf 11 16 [11,6,7,4,10,12,3,2,14,17] (maskVertices 65536) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14,17] 8 := by
  apply prefix_safe_branch 11 17 [11,6,7,4,10,12,3,2,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,4,10,12,3,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_13
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,7,4,10,12,3,2,14] 9 := by
  apply prefix_safe_branch 11 14 [11,6,7,4,10,12,3,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,4,10,12,3,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,7,4,10,12,3,2] 10 := by
  apply prefix_safe_branch 11 2 [11,6,7,4,10,12,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,4,10,12,3,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,7,4,10,12,3,16,17] 9 := by
  exact prefix_safe_leaf 11 17 [11,6,7,4,10,12,3,16] (maskVertices 189223) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,6,7,4,10,12,3,16] 10 := by
  apply prefix_safe_branch 11 16 [11,6,7,4,10,12,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,7,4,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,7,4,10,12,3] 11 := by
  apply prefix_safe_branch 11 3 [11,6,7,4,10,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,4,10,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,7,4,10,12] 12 := by
  apply prefix_safe_branch 11 12 [11,6,7,4,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,7,4,10,12] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,7,4,10] 13 := by
  apply prefix_safe_branch 11 10 [11,6,7,4] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_22

theorem cert_M007_root : PrefixSafe 11 [11,6,7,4] 14 := by
  apply prefix_safe_branch 11 4 [11,6,7] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact cert_M001_root

end OPL181
