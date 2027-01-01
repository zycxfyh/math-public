import OPL181PrefixSafe
import OPL181K007

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,14,17,15,5] 11 := by
  exact prefix_safe_leaf 9 5 [9,1,0,14,17,15] (maskVertices 81404) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,14,17,15,6,7,4] 9 := by
  exact prefix_safe_leaf 9 4 [9,1,0,14,17,15,6,7] (maskVertices 80924) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,14,17,15,6,7,5] 9 := by
  exact prefix_safe_leaf 9 5 [9,1,0,14,17,15,6,7] (maskVertices 288) 10 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,14,17,15,6,7] 10 := by
  apply prefix_safe_branch 9 7 [9,1,0,14,17,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,0,14,17,15,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,14,17,15,6,11,12,3] 8 := by
  exact prefix_safe_leaf 9 3 [9,1,0,14,17,15,6,11,12] (maskVertices 75196) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 9 [9,1,0,14,17,15,6,11,12,10] 8 := by
  exact prefix_safe_leaf 9 10 [9,1,0,14,17,15,6,11,12] (maskVertices 75196) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 9 [9,1,0,14,17,15,6,11,12] 9 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,15,6,11] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,0,14,17,15,6,11] 10 := by
  apply prefix_safe_branch 9 11 [9,1,0,14,17,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,14,17,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 9 [9,1,0,14,17,15,6] 11 := by
  apply prefix_safe_branch 9 6 [9,1,0,14,17,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,0,14,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,0,14,17,15] 12 := by
  apply prefix_safe_branch 9 15 [9,1,0,14,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,0,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,4,7] 7 := by
  exact prefix_safe_leaf 9 7 [9,1,0,14,17,16,3,2,10,4] (maskVertices 39392) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,4,13] 7 := by
  exact prefix_safe_leaf 9 13 [9,1,0,14,17,16,3,2,10,4] (maskVertices 8192) 5 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,4] 8 := by
  apply prefix_safe_branch 9 4 [9,1,0,14,17,16,3,2,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,14,17,16,3,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,12,11,6] 6 := by
  exact prefix_safe_leaf 9 6 [9,1,0,14,17,16,3,2,10,12,11] (maskVertices 41456) 11 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,12,11] 7 := by
  apply prefix_safe_branch 9 11 [9,1,0,14,17,16,3,2,10,12] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,14,17,16,3,2,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10,12] 8 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,16,3,2,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,16,3,2,10,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,0,14,17,16,3,2,10] 9 := by
  apply prefix_safe_branch 9 10 [9,1,0,14,17,16,3,2] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,14,17,16,3,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,0,14,17,16,3,2] 10 := by
  apply prefix_safe_branch 9 2 [9,1,0,14,17,16,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,14,17,16,3,2] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 9 [9,1,0,14,17,16,3,12,10,2] 8 := by
  exact prefix_safe_leaf 9 2 [9,1,0,14,17,16,3,12,10] (maskVertices 4) 2 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,1,0,14,17,16,3,12,10,4,7] 7 := by
  exact prefix_safe_leaf 9 7 [9,1,0,14,17,16,3,12,10,4] (maskVertices 35296) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 9 [9,1,0,14,17,16,3,12,10,4,13] 7 := by
  exact prefix_safe_leaf 9 13 [9,1,0,14,17,16,3,12,10,4] (maskVertices 8192) 5 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 9 [9,1,0,14,17,16,3,12,10,4] 8 := by
  apply prefix_safe_branch 9 4 [9,1,0,14,17,16,3,12,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,14,17,16,3,12,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,0,14,17,16,3,12,10] 9 := by
  apply prefix_safe_branch 9 10 [9,1,0,14,17,16,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,14,17,16,3,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 9 [9,1,0,14,17,16,3,12,11,6] 8 := by
  exact prefix_safe_leaf 9 6 [9,1,0,14,17,16,3,12,11] (maskVertices 42484) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 9 [9,1,0,14,17,16,3,12,11] 9 := by
  apply prefix_safe_branch 9 11 [9,1,0,14,17,16,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,14,17,16,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 9 [9,1,0,14,17,16,3,12] 10 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,17,16,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,17,16,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 9 [9,1,0,14,17,16,3] 11 := by
  apply prefix_safe_branch 9 3 [9,1,0,14,17,16] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,14,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 9 [9,1,0,14,17,16] 12 := by
  apply prefix_safe_branch 9 16 [9,1,0,14,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

theorem cert_K008_root : PrefixSafe 9 [9,1,0,14,17] 13 := by
  apply prefix_safe_branch 9 17 [9,1,0,14] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact cert_K007_root
    · subst z
      exact node_10
    · subst z
      exact node_28

end OPL181
