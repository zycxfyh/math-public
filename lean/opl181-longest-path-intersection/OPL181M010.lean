import OPL181PrefixSafe
import OPL181M008

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,0,1] 5 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,7,4,10,12,3,2,14,0] (maskVertices 205570) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,0,8] 5 := by
  exact prefix_safe_leaf 11 8 [11,6,15,5,7,4,10,12,3,2,14,0] (maskVertices 205570) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,0] 6 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,7,4,10,12,3,2,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,13,1,0] 3 := by
  exact prefix_safe_leaf 11 0 [11,6,15,5,7,4,10,12,3,2,14,17,13,1] (maskVertices 769) 18 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,13,1,9,8] 2 := by
  exact prefix_safe_leaf 11 8 [11,6,15,5,7,4,10,12,3,2,14,17,13,1,9] (maskVertices 257) 10 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,13,1,9] 3 := by
  apply prefix_safe_branch 11 9 [11,6,15,5,7,4,10,12,3,2,14,17,13,1] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,13,1] 4 := by
  apply prefix_safe_branch 11 1 [11,6,15,5,7,4,10,12,3,2,14,17,13] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,13] 5 := by
  apply prefix_safe_branch 11 13 [11,6,15,5,7,4,10,12,3,2,14,17] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14,17,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17,16] 5 := by
  exact prefix_safe_leaf 11 16 [11,6,15,5,7,4,10,12,3,2,14,17] (maskVertices 65536) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14,17] 6 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,7,4,10,12,3,2,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14,17] →
        v = 13 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2,14] 7 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,10,12,3,2] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,2] 8 := by
  apply prefix_safe_branch 11 2 [11,6,15,5,7,4,10,12,3] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,13] 6 := by
  exact prefix_safe_leaf 11 13 [11,6,15,5,7,4,10,12,3,16,17] (maskVertices 25351) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,0,1] 4 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,7,4,10,12,3,16,17,14,0] (maskVertices 8962) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,0,8,9,1] 2 := by
  exact prefix_safe_leaf 11 1 [11,6,15,5,7,4,10,12,3,16,17,14,0,8,9] (maskVertices 8194) 5 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,0,8,9] 3 := by
  apply prefix_safe_branch 11 9 [11,6,15,5,7,4,10,12,3,16,17,14,0,8] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16,17,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,0,8] 4 := by
  apply prefix_safe_branch 11 8 [11,6,15,5,7,4,10,12,3,16,17,14,0] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16,17,14,0,8] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,0] 5 := by
  apply prefix_safe_branch 11 0 [11,6,15,5,7,4,10,12,3,16,17,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14,2] 5 := by
  exact prefix_safe_leaf 11 2 [11,6,15,5,7,4,10,12,3,16,17,14] (maskVertices 4) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17,14] 6 := by
  apply prefix_safe_branch 11 14 [11,6,15,5,7,4,10,12,3,16,17] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16,17] 7 := by
  apply prefix_safe_branch 11 17 [11,6,15,5,7,4,10,12,3,16] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16,17] →
        v = 13 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3,16] 8 := by
  apply prefix_safe_branch 11 16 [11,6,15,5,7,4,10,12,3] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 11 [11,6,15,5,7,4,10,12,3] 9 := by
  apply prefix_safe_branch 11 3 [11,6,15,5,7,4,10,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,15,5,7,4,10,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,6,15,5,7,4,10,12] 10 := by
  apply prefix_safe_branch 11 12 [11,6,15,5,7,4,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [11,6,15,5,7,4,10,12] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

theorem cert_M010_root : PrefixSafe 11 [11,6,15,5,7,4,10] 11 := by
  apply prefix_safe_branch 11 10 [11,6,15,5,7,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,15,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M008_root
    · subst z
      exact node_24

end OPL181
