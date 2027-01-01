import OPL181PrefixSafe
import OPL181K010

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,2,10] 5 := by
  exact prefix_safe_leaf 9 10 [9,1,13,4,7,5,15,6,11,12,3,2] (maskVertices 1024) 2 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,2,14,0] 4 := by
  exact prefix_safe_leaf 9 0 [9,1,13,4,7,5,15,6,11,12,3,2,14] (maskVertices 257) 10 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,2,14,17] 4 := by
  exact prefix_safe_leaf 9 17 [9,1,13,4,7,5,15,6,11,12,3,2,14] (maskVertices 196608) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,2,14] 5 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,7,5,15,6,11,12,3,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,3,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,2] 6 := by
  apply prefix_safe_branch 9 2 [9,1,13,4,7,5,15,6,11,12,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,16,17] 5 := by
  exact prefix_safe_leaf 9 17 [9,1,13,4,7,5,15,6,11,12,3,16] (maskVertices 148741) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3,16] 6 := by
  apply prefix_safe_branch 9 16 [9,1,13,4,7,5,15,6,11,12,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,3] 7 := by
  apply prefix_safe_branch 9 3 [9,1,13,4,7,5,15,6,11,12] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,3,16,17] 3 := by
  exact prefix_safe_leaf 9 17 [9,1,13,4,7,5,15,6,11,12,10,2,3,16] (maskVertices 147713) 17 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,3,16] 4 := by
  apply prefix_safe_branch 9 16 [9,1,13,4,7,5,15,6,11,12,10,2,3] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,10,2,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,3] 5 := by
  apply prefix_safe_branch 9 3 [9,1,13,4,7,5,15,6,11,12,10,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,10,2,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,14,0] 4 := by
  exact prefix_safe_leaf 9 0 [9,1,13,4,7,5,15,6,11,12,10,2,14] (maskVertices 257) 10 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,14,17] 4 := by
  exact prefix_safe_leaf 9 17 [9,1,13,4,7,5,15,6,11,12,10,2,14] (maskVertices 196616) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2,14] 5 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,7,5,15,6,11,12,10,2] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10,2] 6 := by
  apply prefix_safe_branch 9 2 [9,1,13,4,7,5,15,6,11,12,10] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12,10] 7 := by
  apply prefix_safe_branch 9 10 [9,1,13,4,7,5,15,6,11,12] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12,10] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11,12] 8 := by
  apply prefix_safe_branch 9 12 [9,1,13,4,7,5,15,6,11] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,13,4,7,5,15,6,11] 9 := by
  apply prefix_safe_branch 9 11 [9,1,13,4,7,5,15,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,4,7,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 9 [9,1,13,4,7,5,15,6] 10 := by
  apply prefix_safe_branch 9 6 [9,1,13,4,7,5,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,13,4,7,5,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,13,4,7,5,15,17,14,0] 8 := by
  exact prefix_safe_leaf 9 0 [9,1,13,4,7,5,15,17,14] (maskVertices 257) 10 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 9 [9,1,13,4,7,5,15,17,14,2] 8 := by
  exact prefix_safe_leaf 9 2 [9,1,13,4,7,5,15,17,14] (maskVertices 72780) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 9 [9,1,13,4,7,5,15,17,14] 9 := by
  apply prefix_safe_branch 9 14 [9,1,13,4,7,5,15,17] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,4,7,5,15,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,13,4,7,5,15,17,16] 9 := by
  exact prefix_safe_leaf 9 16 [9,1,13,4,7,5,15,17] (maskVertices 89421) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 9 [9,1,13,4,7,5,15,17] 10 := by
  apply prefix_safe_branch 9 17 [9,1,13,4,7,5,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,4,7,5,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 9 [9,1,13,4,7,5,15] 11 := by
  apply prefix_safe_branch 9 15 [9,1,13,4,7,5] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,4,7,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_24

theorem cert_K011_root : PrefixSafe 9 [9,1,13,4,7,5] 12 := by
  apply prefix_safe_branch 9 5 [9,1,13,4,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K010_root
    · subst z
      exact node_25

end OPL181
