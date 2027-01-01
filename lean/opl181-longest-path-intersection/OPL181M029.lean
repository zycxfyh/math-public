import OPL181PrefixSafe
import OPL181M028

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,16,17,13,1,0] 10 := by
  exact prefix_safe_leaf 11 0 [11,12,3,16,17,13,1] (maskVertices 51189) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,16,17,13,1,9] 10 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,13,1] (maskVertices 51189) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,16,17,13,1] 11 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,16,17,13,4,7,5,8] 8 := by
  exact prefix_safe_leaf 11 8 [11,12,3,16,17,13,4,7,5] (maskVertices 18183) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,12,3,16,17,13,4,7,5,15] 8 := by
  exact prefix_safe_leaf 11 15 [11,12,3,16,17,13,4,7,5] (maskVertices 32832) 9 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,12,3,16,17,13,4,7,5] 9 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,13,4,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,16,17,13,4,7,6] 9 := by
  exact prefix_safe_leaf 11 6 [11,12,3,16,17,13,4,7] (maskVertices 51047) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,12,3,16,17,13,4,7] 10 := by
  apply prefix_safe_branch 11 7 [11,12,3,16,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,16,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14,0,1] 6 := by
  exact prefix_safe_leaf 11 1 [11,12,3,16,17,13,4,10,2,14,0] (maskVertices 33762) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14,0,8,5] 5 := by
  exact prefix_safe_leaf 11 5 [11,12,3,16,17,13,4,10,2,14,0,8] (maskVertices 32992) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14,0,8,9] 5 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,13,4,10,2,14,0,8] (maskVertices 514) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14,0,8] 6 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,13,4,10,2,14,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,13,4,10,2,14,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14,0] 7 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,13,4,10,2,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,13,4,10,2,14,0] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2,14] 8 := by
  apply prefix_safe_branch 11 14 [11,12,3,16,17,13,4,10,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,16,17,13,4,10,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,12,3,16,17,13,4,10,2] 9 := by
  apply prefix_safe_branch 11 2 [11,12,3,16,17,13,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,12,3,16,17,13,4,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 11 [11,12,3,16,17,13,4,10] 10 := by
  apply prefix_safe_branch 11 10 [11,12,3,16,17,13,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,12,3,16,17,13,4,10] →
        v = 2 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 11 [11,12,3,16,17,13,4] 11 := by
  apply prefix_safe_branch 11 4 [11,12,3,16,17,13] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,16,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,16,17,13] 12 := by
  apply prefix_safe_branch 11 13 [11,12,3,16,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,16,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,16,17,15,5] 11 := by
  exact prefix_safe_leaf 11 5 [11,12,3,16,17,15] (maskVertices 26615) 18 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,12,3,16,17,15,6,7,4] 9 := by
  exact prefix_safe_leaf 11 4 [11,12,3,16,17,15,6,7] (maskVertices 26423) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,0,1,9] 5 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,15,6,7,5,8,0,1] (maskVertices 512) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,0,1,13] 5 := by
  exact prefix_safe_leaf 11 13 [11,12,3,16,17,15,6,7,5,8,0,1] (maskVertices 25620) 17 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,0,1] 6 := by
  apply prefix_safe_branch 11 1 [11,12,3,16,17,15,6,7,5,8,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,16,17,15,6,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,0,14] 6 := by
  exact prefix_safe_leaf 11 14 [11,12,3,16,17,15,6,7,5,8,0] (maskVertices 26134) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_25 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,0] 7 := by
  apply prefix_safe_branch 11 0 [11,12,3,16,17,15,6,7,5,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,16,17,15,6,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_23
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8,9] 7 := by
  exact prefix_safe_leaf 11 9 [11,12,3,16,17,15,6,7,5,8] (maskVertices 26135) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_27 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5,8] 8 := by
  apply prefix_safe_branch 11 8 [11,12,3,16,17,15,6,7,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,16,17,15,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_25
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 11 [11,12,3,16,17,15,6,7,5] 9 := by
  apply prefix_safe_branch 11 5 [11,12,3,16,17,15,6,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,16,17,15,6,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

private theorem node_29 : PrefixSafe 11 [11,12,3,16,17,15,6,7] 10 := by
  apply prefix_safe_branch 11 7 [11,12,3,16,17,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,16,17,15,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 11 [11,12,3,16,17,15,6] 11 := by
  apply prefix_safe_branch 11 6 [11,12,3,16,17,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,16,17,15,6] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_29

private theorem node_31 : PrefixSafe 11 [11,12,3,16,17,15] 12 := by
  apply prefix_safe_branch 11 15 [11,12,3,16,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,16,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_30

theorem cert_M029_root : PrefixSafe 11 [11,12,3,16,17] 13 := by
  apply prefix_safe_branch 11 17 [11,12,3,16] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,16,17] →
        v = 13 ∨ v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_18
    · subst z
      exact cert_M028_root
    · subst z
      exact node_31

end OPL181
