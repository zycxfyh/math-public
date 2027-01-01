import OPL181PrefixSafe
import OPL181R009
import OPL181R010

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,10,4,7,6,11] 10 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,4,7,6] (maskVertices 2048) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,10,4,7,6,15] 10 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,4,7,6] (maskVertices 189223) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,10,4,7,6] 11 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,4,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,4,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,3,12,10,4,7] 12 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,4] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R009_root
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6,11] 2 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6] (maskVertices 2048) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6,15] 2 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6] (maskVertices 32768) 1 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6] 3 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,4,13,17,14,0,1,9,8,5,7] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1,9,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5,7] 4 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,4,13,17,14,0,1,9,8,5] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1,9,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,4,13,17,14,0,1,9,8,5] (maskVertices 35008) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8,5] 5 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,4,13,17,14,0,1,9,8] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1,9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9,8] 6 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,4,13,17,14,0,1,9] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1,9,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1,9] 7 := by
  apply prefix_safe_branch 16 9 [16,3,12,10,4,13,17,14,0,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,12,10,4,13,17,14,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,1] →
        v = 9 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5,7,6,11] 4 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,4,13,17,14,0,8,5,7,6] (maskVertices 2048) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5,7,6,15] 4 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,4,13,17,14,0,8,5,7,6] (maskVertices 32768) 1 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5,7,6] 5 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,4,13,17,14,0,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5,7] 6 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,4,13,17,14,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,4,13,17,14,0,8,5] (maskVertices 35008) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,5] 7 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,4,13,17,14,0,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,3,12,10,4,13,17,14,0,8] (maskVertices 514) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0,8] 8 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,4,13,17,14,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,12,10,4,13,17,14,0] 9 := by
  apply prefix_safe_branch 16 0 [16,3,12,10,4,13,17,14] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,10,4,13,17,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,12,10,4,13,17,14,2] 9 := by
  exact prefix_safe_leaf 16 2 [16,3,12,10,4,13,17,14] (maskVertices 4) 9 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 16 [16,3,12,10,4,13,17,14] 10 := by
  apply prefix_safe_branch 16 14 [16,3,12,10,4,13,17] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,10,4,13,17,14] →
        v = 0 ∨ v = 2 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,12,10,4,13,17,15,5] 9 := by
  exact prefix_safe_leaf 16 5 [16,3,12,10,4,13,17,15] (maskVertices 19431) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 16 [16,3,12,10,4,13,17,15,6,7] 8 := by
  exact prefix_safe_leaf 16 7 [16,3,12,10,4,13,17,15,6] (maskVertices 17319) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_27 : PrefixSafe 16 [16,3,12,10,4,13,17,15,6,11] 8 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,4,13,17,15,6] (maskVertices 2048) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_28 : PrefixSafe 16 [16,3,12,10,4,13,17,15,6] 9 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,4,13,17,15] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,4,13,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_26
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 16 [16,3,12,10,4,13,17,15] 10 := by
  apply prefix_safe_branch 16 15 [16,3,12,10,4,13,17] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,10,4,13,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_25
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 16 [16,3,12,10,4,13,17] 11 := by
  apply prefix_safe_branch 16 17 [16,3,12,10,4,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,10,4,13,17] →
        v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_29

private theorem node_31 : PrefixSafe 16 [16,3,12,10,4,13] 12 := by
  apply prefix_safe_branch 16 13 [16,3,12,10,4] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,10,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R010_root
    · subst z
      exact node_30

theorem cert_R011_root : PrefixSafe 16 [16,3,12,10,4] 13 := by
  apply prefix_safe_branch 16 4 [16,3,12,10] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_31

end OPL181
