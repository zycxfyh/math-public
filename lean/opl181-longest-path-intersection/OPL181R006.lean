import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,4,13,1] 5 := by
  exact prefix_safe_leaf 16 1 [16,3,12,10,2,14,0,8,5,7,4,13] (maskVertices 514) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,4,13,17] 5 := by
  exact prefix_safe_leaf 16 17 [16,3,12,10,2,14,0,8,5,7,4,13] (maskVertices 165952) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,4,13] 6 := by
  apply prefix_safe_branch 16 13 [16,3,12,10,2,14,0,8,5,7,4] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,10,2,14,0,8,5,7,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,4] 7 := by
  apply prefix_safe_branch 16 4 [16,3,12,10,2,14,0,8,5,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,10,2,14,0,8,5,7,4] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,6,11] 6 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,0,8,5,7,6] (maskVertices 2048) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,6,15] 6 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,0,8,5,7,6] (maskVertices 172562) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7,6] 7 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,0,8,5,7] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,0,8,5,7,6] →
        v = 11 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,7] 8 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,0,8,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5,15] 8 := by
  exact prefix_safe_leaf 16 15 [16,3,12,10,2,14,0,8,5] (maskVertices 174802) 32 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,3,12,10,2,14,0,8,5] 9 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,0,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15,6] 2 := by
  exact prefix_safe_leaf 16 6 [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15] (maskVertices 2112) 32 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15,17] 2 := by
  exact prefix_safe_leaf 16 17 [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15] (maskVertices 131072) 17 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15] 3 := by
  apply prefix_safe_branch 16 15 [16,3,12,10,2,14,0,8,9,1,13,4,7,5] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,4,7,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7,5] 4 := by
  apply prefix_safe_branch 16 5 [16,3,12,10,2,14,0,8,9,1,13,4,7] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,4,7,5] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7,6] 4 := by
  exact prefix_safe_leaf 16 6 [16,3,12,10,2,14,0,8,9,1,13,4,7] (maskVertices 165984) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4,7] 5 := by
  apply prefix_safe_branch 16 7 [16,3,12,10,2,14,0,8,9,1,13,4] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,4] 6 := by
  apply prefix_safe_branch 16 4 [16,3,12,10,2,14,0,8,9,1,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,4] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17,15,5] 4 := by
  exact prefix_safe_leaf 16 5 [16,3,12,10,2,14,0,8,9,1,13,17,15] (maskVertices 2288) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17,15,6,7] 3 := by
  exact prefix_safe_leaf 16 7 [16,3,12,10,2,14,0,8,9,1,13,17,15,6] (maskVertices 176) 11 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17,15,6,11] 3 := by
  exact prefix_safe_leaf 16 11 [16,3,12,10,2,14,0,8,9,1,13,17,15,6] (maskVertices 2048) 32 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17,15,6] 4 := by
  apply prefix_safe_branch 16 6 [16,3,12,10,2,14,0,8,9,1,13,17,15] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17,15] 5 := by
  apply prefix_safe_branch 16 15 [16,3,12,10,2,14,0,8,9,1,13,17] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13,17] 6 := by
  apply prefix_safe_branch 16 17 [16,3,12,10,2,14,0,8,9,1,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13,17] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1,13] 7 := by
  apply prefix_safe_branch 16 13 [16,3,12,10,2,14,0,8,9,1] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1,13] →
        v = 4 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,12,10,2,14,0,8,9] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

private theorem node_26 : PrefixSafe 16 [16,3,12,10,2,14,0,8,9] 9 := by
  apply prefix_safe_branch 16 9 [16,3,12,10,2,14,0,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [16,3,12,10,2,14,0,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_25

theorem cert_R006_root : PrefixSafe 16 [16,3,12,10,2,14,0,8] 10 := by
  apply prefix_safe_branch 16 8 [16,3,12,10,2,14,0] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,10,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_26

end OPL181
