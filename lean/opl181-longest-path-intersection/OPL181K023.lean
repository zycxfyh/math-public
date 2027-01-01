import OPL181PrefixSafe
import OPL181PrefixPilot

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,8,5,7,4,10,2,3,12,11,6] 7 := by
  exact prefix_safe_leaf 9 6 [9,8,5,7,4,10,2,3,12,11] (maskVertices 254019) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,8,5,7,4,10,2,3,12,11] 8 := by
  apply prefix_safe_branch 9 11 [9,8,5,7,4,10,2,3,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,8,5,7,4,10,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_1

private theorem node_3 : PrefixSafe 9 [9,8,5,7,4,10,2,3,12] 9 := by
  apply prefix_safe_branch 9 12 [9,8,5,7,4,10,2,3] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,8,5,7,4,10,2,3,12] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 9 [9,8,5,7,4,10,2,3,16] 9 := by
  exact prefix_safe_leaf 9 16 [9,8,5,7,4,10,2,3] (maskVertices 260163) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 9 [9,8,5,7,4,10,2,3] 10 := by
  apply prefix_safe_branch 9 3 [9,8,5,7,4,10,2] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,8,5,7,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 9 [9,8,5,7,4,10,2,14,0] 9 := by
  exact prefix_safe_leaf 9 0 [9,8,5,7,4,10,2,14] (maskVertices 243787) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 9 [9,8,5,7,4,10,2,14,17] 9 := by
  exact prefix_safe_leaf 9 17 [9,8,5,7,4,10,2,14] (maskVertices 243787) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,8,5,7,4,10,2,14] 10 := by
  apply prefix_safe_branch 9 14 [9,8,5,7,4,10,2] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,8,5,7,4,10,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,8,5,7,4,10,2] 11 := by
  apply prefix_safe_branch 9 2 [9,8,5,7,4,10] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,8,5,7,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 9 [9,8,5,7,4,10,12] 11 := by
  exact prefix_safe_leaf 9 12 [9,8,5,7,4,10] (maskVertices 260175) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 9 [9,8,5,7,4,10] 12 := by
  apply prefix_safe_branch 9 10 [9,8,5,7,4] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,2] 8 := by
  exact prefix_safe_leaf 9 2 [9,8,5,7,4,13,1,0,14] (maskVertices 236620) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17,15] 7 := by
  exact prefix_safe_leaf 9 15 [9,8,5,7,4,13,1,0,14,17] (maskVertices 105548) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17,16,3,2] 5 := by
  exact prefix_safe_leaf 9 2 [9,8,5,7,4,13,1,0,14,17,16,3] (maskVertices 40004) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17,16,3,12] 5 := by
  exact prefix_safe_leaf 9 12 [9,8,5,7,4,13,1,0,14,17,16,3] (maskVertices 40004) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17,16,3] 6 := by
  apply prefix_safe_branch 9 3 [9,8,5,7,4,13,1,0,14,17,16] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,8,5,7,4,13,1,0,14,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17,16] 7 := by
  apply prefix_safe_branch 9 16 [9,8,5,7,4,13,1,0,14,17] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,8,5,7,4,13,1,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14,17] 8 := by
  apply prefix_safe_branch 9 17 [9,8,5,7,4,13,1,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,5,7,4,13,1,0,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 9 [9,8,5,7,4,13,1,0,14] 9 := by
  apply prefix_safe_branch 9 14 [9,8,5,7,4,13,1,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,8,5,7,4,13,1,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 9 [9,8,5,7,4,13,1,0] 10 := by
  apply prefix_safe_branch 9 0 [9,8,5,7,4,13,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,8,5,7,4,13,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 9 [9,8,5,7,4,13,1] 11 := by
  apply prefix_safe_branch 9 1 [9,8,5,7,4,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [9,8,5,7,4,13,1] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,8,5,7,4,13,17,14,0] 9 := by
  exact prefix_safe_leaf 9 0 [9,8,5,7,4,13,17,14] (maskVertices 3) 10 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 9 [9,8,5,7,4,13,17,14,2] 9 := by
  exact prefix_safe_leaf 9 2 [9,8,5,7,4,13,17,14] (maskVertices 105548) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 9 [9,8,5,7,4,13,17,14] 10 := by
  apply prefix_safe_branch 9 14 [9,8,5,7,4,13,17] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,8,5,7,4,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 9 [9,8,5,7,4,13,17,15] 10 := by
  exact prefix_safe_leaf 9 15 [9,8,5,7,4,13,17] (maskVertices 121935) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 9 [9,8,5,7,4,13,17,16] 10 := by
  exact prefix_safe_leaf 9 16 [9,8,5,7,4,13,17] (maskVertices 121935) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_27 : PrefixSafe 9 [9,8,5,7,4,13,17] 11 := by
  apply prefix_safe_branch 9 17 [9,8,5,7,4,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,5,7,4,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_24
    · subst z
      exact node_25
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 9 [9,8,5,7,4,13] 12 := by
  apply prefix_safe_branch 9 13 [9,8,5,7,4] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,8,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 9 [9,8,5,7,4] 13 := by
  apply prefix_safe_branch 9 4 [9,8,5,7] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_28

theorem cert_K023_root : PrefixSafe 9 [9,8,5,7] 14 := by
  apply prefix_safe_branch 9 7 [9,8,5] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_29
    · subst z
      exact pilot_root

end OPL181
