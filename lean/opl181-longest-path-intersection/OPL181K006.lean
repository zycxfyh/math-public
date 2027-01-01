import OPL181PrefixSafe
import OPL181K005

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4,7] 4 := by
  exact prefix_safe_leaf 9 7 [9,1,0,8,5,15,6,11,12,3,2,10,4] (maskVertices 128) 11 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17,14] 2 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17] (maskVertices 16384) 0 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17,16] 2 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17] 3 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,15,6,11,12,3,2,10,4,13] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,2,10,4,13,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4,13] 4 := by
  apply prefix_safe_branch 9 13 [9,1,0,8,5,15,6,11,12,3,2,10,4] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,2,10,4,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10,4] 5 := by
  apply prefix_safe_branch 9 4 [9,1,0,8,5,15,6,11,12,3,2,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,10] 6 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,15,6,11,12,3,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,2,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2,14] 6 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,15,6,11,12,3,2] (maskVertices 222352) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,15,6,11,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,16,17] 6 := by
  exact prefix_safe_leaf 9 17 [9,1,0,8,5,15,6,11,12,3,16] (maskVertices 156820) 17 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3,16] 7 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,15,6,11,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,3] 8 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,15,6,11,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,2,3,16,17] 4 := by
  exact prefix_safe_leaf 9 17 [9,1,0,8,5,15,6,11,12,10,2,3,16] (maskVertices 155792) 17 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,2,3,16] 5 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,15,6,11,12,10,2,3] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,10,2,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,2,3] 6 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,15,6,11,12,10,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,10,2,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,2,14] 6 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,15,6,11,12,10,2] (maskVertices 221336) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,15,6,11,12,10] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10,4] 7 := by
  exact prefix_safe_leaf 9 4 [9,1,0,8,5,15,6,11,12,10] (maskVertices 221340) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12,10] 8 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,15,6,11,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,0,8,5,15,6,11,12] 9 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,15,6,11] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,0,8,5,15,6,11] 10 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,0,8,5,15,6] 11 := by
  apply prefix_safe_branch 9 6 [9,1,0,8,5,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,0,8,5,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K005_root
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,0,8,5,15,17,13] 10 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,15,17] (maskVertices 97500) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 9 [9,1,0,8,5,15,17,14] 10 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,15,17] (maskVertices 97500) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 9 [9,1,0,8,5,15,17,16] 10 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,15,17] (maskVertices 97500) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 9 [9,1,0,8,5,15,17] 11 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_23
    · subst z
      exact node_24
    · subst z
      exact node_25

theorem cert_K006_root : PrefixSafe 9 [9,1,0,8,5,15] 12 := by
  apply prefix_safe_branch 9 15 [9,1,0,8,5] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,0,8,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_26

end OPL181
