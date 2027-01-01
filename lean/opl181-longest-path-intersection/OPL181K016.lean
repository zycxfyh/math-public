import OPL181PrefixSafe
import OPL181K015

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4,7,5,8] 5 := by
  exact prefix_safe_leaf 9 8 [9,1,13,17,14,2,3,12,10,4,7,5] (maskVertices 257) 10 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4,7,5,15] 5 := by
  exact prefix_safe_leaf 9 15 [9,1,13,17,14,2,3,12,10,4,7,5] (maskVertices 34880) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4,7,5] 6 := by
  apply prefix_safe_branch 9 5 [9,1,13,17,14,2,3,12,10,4,7] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,17,14,2,3,12,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4,7,6] 6 := by
  exact prefix_safe_leaf 9 6 [9,1,13,17,14,2,3,12,10,4,7] (maskVertices 35169) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4,7] 7 := by
  apply prefix_safe_branch 9 7 [9,1,13,17,14,2,3,12,10,4] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,13,17,14,2,3,12,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10,4] 8 := by
  apply prefix_safe_branch 9 4 [9,1,13,17,14,2,3,12,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,13,17,14,2,3,12,10,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,13,17,14,2,3,12,10] 9 := by
  apply prefix_safe_branch 9 10 [9,1,13,17,14,2,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,13,17,14,2,3,12,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,13,17,14,2,3,12,11,6] 8 := by
  exact prefix_safe_leaf 9 6 [9,1,13,17,14,2,3,12,11] (maskVertices 34289) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,13,17,14,2,3,12,11] 9 := by
  apply prefix_safe_branch 9 11 [9,1,13,17,14,2,3,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,17,14,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,13,17,14,2,3,12] 10 := by
  apply prefix_safe_branch 9 12 [9,1,13,17,14,2,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,17,14,2,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,13,17,14,2,3,16] 10 := by
  exact prefix_safe_leaf 9 16 [9,1,13,17,14,2,3] (maskVertices 65536) 26 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,1,13,17,14,2,3] 11 := by
  apply prefix_safe_branch 9 3 [9,1,13,17,14,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,17,14,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,13,17,14,2,10,4,7,5,8] 7 := by
  exact prefix_safe_leaf 9 8 [9,1,13,17,14,2,10,4,7,5] (maskVertices 257) 10 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,1,13,17,14,2,10,4,7,5,15] 7 := by
  exact prefix_safe_leaf 9 15 [9,1,13,17,14,2,10,4,7,5] (maskVertices 104520) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,13,17,14,2,10,4,7,5] 8 := by
  apply prefix_safe_branch 9 5 [9,1,13,17,14,2,10,4,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,13,17,14,2,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,13,17,14,2,10,4,7,6] 8 := by
  exact prefix_safe_leaf 9 6 [9,1,13,17,14,2,10,4,7] (maskVertices 104809) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,1,13,17,14,2,10,4,7] 9 := by
  apply prefix_safe_branch 9 7 [9,1,13,17,14,2,10,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,13,17,14,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,13,17,14,2,10,4] 10 := by
  apply prefix_safe_branch 9 4 [9,1,13,17,14,2,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,13,17,14,2,10,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 9 [9,1,13,17,14,2,10,12,3] 9 := by
  exact prefix_safe_leaf 9 3 [9,1,13,17,14,2,10,12] (maskVertices 65544) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,1,13,17,14,2,10,12,11,6] 8 := by
  exact prefix_safe_leaf 9 6 [9,1,13,17,14,2,10,12,11] (maskVertices 33265) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 9 [9,1,13,17,14,2,10,12,11] 9 := by
  apply prefix_safe_branch 9 11 [9,1,13,17,14,2,10,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,13,17,14,2,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,13,17,14,2,10,12] 10 := by
  apply prefix_safe_branch 9 12 [9,1,13,17,14,2,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,17,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,13,17,14,2,10] 11 := by
  apply prefix_safe_branch 9 10 [9,1,13,17,14,2] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,13,17,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 9 [9,1,13,17,14,2] 12 := by
  apply prefix_safe_branch 9 2 [9,1,13,17,14] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,13,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_23

theorem cert_K016_root : PrefixSafe 9 [9,1,13,17,14] 13 := by
  apply prefix_safe_branch 9 14 [9,1,13,17] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K015_root
    · subst z
      exact node_24

end OPL181
