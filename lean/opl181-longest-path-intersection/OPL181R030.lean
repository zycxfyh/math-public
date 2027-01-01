import OPL181PrefixSafe
import OPL181R028

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,17,15,5,7,4,10,2] 10 := by
  exact prefix_safe_leaf 16 2 [16,17,15,5,7,4,10] (maskVertices 31567) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,17,15,5,7,4,10,12] 10 := by
  exact prefix_safe_leaf 16 12 [16,17,15,5,7,4,10] (maskVertices 31567) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,17,15,5,7,4,10] 11 := by
  apply prefix_safe_branch 16 10 [16,17,15,5,7,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [16,17,15,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,17,15,5,7,4,13,1,0] 9 := by
  exact prefix_safe_leaf 16 0 [16,17,15,5,7,4,13,1] (maskVertices 24397) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8,0,14,2,3] 4 := by
  exact prefix_safe_leaf 16 3 [16,17,15,5,7,4,13,1,9,8,0,14,2] (maskVertices 7240) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8,0,14,2,10] 4 := by
  exact prefix_safe_leaf 16 10 [16,17,15,5,7,4,13,1,9,8,0,14,2] (maskVertices 7240) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8,0,14,2] 5 := by
  apply prefix_safe_branch 16 2 [16,17,15,5,7,4,13,1,9,8,0,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,15,5,7,4,13,1,9,8,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8,0,14] 6 := by
  apply prefix_safe_branch 16 14 [16,17,15,5,7,4,13,1,9,8,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,17,15,5,7,4,13,1,9,8,0,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8,0] 7 := by
  apply prefix_safe_branch 16 0 [16,17,15,5,7,4,13,1,9,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,17,15,5,7,4,13,1,9,8,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9,8] 8 := by
  apply prefix_safe_branch 16 8 [16,17,15,5,7,4,13,1,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,17,15,5,7,4,13,1,9,8] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 16 [16,17,15,5,7,4,13,1,9] 9 := by
  apply prefix_safe_branch 16 9 [16,17,15,5,7,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,17,15,5,7,4,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,17,15,5,7,4,13,1] 10 := by
  apply prefix_safe_branch 16 1 [16,17,15,5,7,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,17,15,5,7,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 16 [16,17,15,5,7,4,13] 11 := by
  apply prefix_safe_branch 16 13 [16,17,15,5,7,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,17,15,5,7,4,13] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,17,15,5,7,4] 12 := by
  apply prefix_safe_branch 16 4 [16,17,15,5,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,17,15,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 16 [16,17,15,5,7,6,11,12] 10 := by
  exact prefix_safe_leaf 16 12 [16,17,15,5,7,6,11] (maskVertices 30495) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,17,15,5,7,6,11] 11 := by
  apply prefix_safe_branch 16 11 [16,17,15,5,7,6] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,15,5,7,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 16 [16,17,15,5,7,6] 12 := by
  apply prefix_safe_branch 16 6 [16,17,15,5,7] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,15,5,7,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,17,15,5,7] 13 := by
  apply prefix_safe_branch 16 7 [16,17,15,5] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,17,15,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,17,15,5,8] 13 := by
  exact prefix_safe_leaf 16 8 [16,17,15,5] (maskVertices 32735) 32 13
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,17,15,5] 14 := by
  apply prefix_safe_branch 16 5 [16,17,15] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,17,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 16 [16,17,15,6,11,12,3,2,10] 9 := by
  exact prefix_safe_leaf 16 10 [16,17,15,6,11,12,3,2] (maskVertices 26547) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 16 [16,17,15,6,11,12,3,2,14] 9 := by
  exact prefix_safe_leaf 16 14 [16,17,15,6,11,12,3,2] (maskVertices 26547) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 16 [16,17,15,6,11,12,3,2] 10 := by
  apply prefix_safe_branch 16 2 [16,17,15,6,11,12,3] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,17,15,6,11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,17,15,6,11,12,3] 11 := by
  apply prefix_safe_branch 16 3 [16,17,15,6,11,12] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,17,15,6,11,12,3] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 16 [16,17,15,6,11,12,10] 11 := by
  exact prefix_safe_leaf 16 10 [16,17,15,6,11,12] (maskVertices 26559) 18 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 16 [16,17,15,6,11,12] 12 := by
  apply prefix_safe_branch 16 12 [16,17,15,6,11] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,17,15,6,11,12] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,17,15,6,11] 13 := by
  apply prefix_safe_branch 16 11 [16,17,15,6] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,17,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

private theorem node_28 : PrefixSafe 16 [16,17,15,6] 14 := by
  apply prefix_safe_branch 16 6 [16,17,15] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R028_root
    · subst z
      exact node_27

theorem cert_R030_root : PrefixSafe 16 [16,17,15] 15 := by
  apply prefix_safe_branch 16 15 [16,17] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_28

end OPL181
