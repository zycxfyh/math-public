import OPL181PrefixSafe

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3,12,10] 4 := by
  exact prefix_safe_leaf 9 10 [9,1,0,8,5,7,4,13,17,14,2,3,12] (maskVertices 1024) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3,12,11,6] 3 := by
  exact prefix_safe_leaf 9 6 [9,1,0,8,5,7,4,13,17,14,2,3,12,11] (maskVertices 32832) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3,12,11] 4 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,7,4,13,17,14,2,3,12] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3,12] 5 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,7,4,13,17,14,2,3] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3,16] 5 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,7,4,13,17,14,2,3] (maskVertices 65536) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,3] 6 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,7,4,13,17,14,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,10,12,3] 4 := by
  exact prefix_safe_leaf 9 3 [9,1,0,8,5,7,4,13,17,14,2,10,12] (maskVertices 65544) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,10,12,11,6] 3 := by
  exact prefix_safe_leaf 9 6 [9,1,0,8,5,7,4,13,17,14,2,10,12,11] (maskVertices 32832) 9 3
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,10,12,11] 4 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,7,4,13,17,14,2,10,12] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,10,12] 5 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,7,4,13,17,14,2,10] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2,10] 6 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,7,4,13,17,14,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2,10] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,7,4,13,17,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,14] 8 := by
  apply prefix_safe_branch 9 14 [9,1,0,8,5,7,4,13,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,14] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,15,6,11,12] 5 := by
  exact prefix_safe_leaf 9 12 [9,1,0,8,5,7,4,13,17,15,6,11] (maskVertices 87052) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,15,6,11] 6 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,7,4,13,17,15,6] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,15,6] 7 := by
  apply prefix_safe_branch 9 6 [9,1,0,8,5,7,4,13,17,15] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,15,6] →
        v = 11 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,15] 8 := by
  apply prefix_safe_branch 9 15 [9,1,0,8,5,7,4,13,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,15] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16,3,2] 6 := by
  exact prefix_safe_leaf 9 2 [9,1,0,8,5,7,4,13,17,16,3] (maskVertices 56388) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16,3,12,10] 5 := by
  exact prefix_safe_leaf 9 10 [9,1,0,8,5,7,4,13,17,16,3,12] (maskVertices 17412) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16,3,12,11] 5 := by
  exact prefix_safe_leaf 9 11 [9,1,0,8,5,7,4,13,17,16,3,12] (maskVertices 34880) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16,3,12] 6 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,7,4,13,17,16,3] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,16,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16,3] 7 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,7,4,13,17,16] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17,16] 8 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,7,4,13,17] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 9 [9,1,0,8,5,7,4,13,17] 9 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,4,13] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,4,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_13
    · subst z
      exact node_17
    · subst z
      exact node_23

theorem cert_K002_root : PrefixSafe 9 [9,1,0,8,5,7,4,13] 10 := by
  apply prefix_safe_branch 9 13 [9,1,0,8,5,7,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,1,0,8,5,7,4,13] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_24

end OPL181
