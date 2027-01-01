import OPL181PrefixSafe
import OPL181R005
import OPL181R004
import OPL181R015

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,2,14,0] 13 := by
  exact prefix_safe_leaf 16 0 [16,3,2,14] (maskVertices 180211) 32 13
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,2,14,17,15,5,7] 10 := by
  exact prefix_safe_leaf 16 7 [16,3,2,14,17,15,5] (maskVertices 16339) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,2,14,17,15,5,8] 10 := by
  exact prefix_safe_leaf 16 8 [16,3,2,14,17,15,5] (maskVertices 16339) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,2,14,17,15,5] 11 := by
  apply prefix_safe_branch 16 5 [16,3,2,14,17,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,14,17,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,2,14,17,15,6,7,4] 9 := by
  exact prefix_safe_leaf 16 4 [16,3,2,14,17,15,6,7] (maskVertices 16179) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8,0,1,9] 5 := by
  exact prefix_safe_leaf 16 9 [16,3,2,14,17,15,6,7,5,8,0,1] (maskVertices 512) 18 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8,0,1,13] 5 := by
  exact prefix_safe_leaf 16 13 [16,3,2,14,17,15,6,7,5,8,0,1] (maskVertices 15376) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8,0,1] 6 := by
  apply prefix_safe_branch 16 1 [16,3,2,14,17,15,6,7,5,8,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,2,14,17,15,6,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8,0] 7 := by
  apply prefix_safe_branch 16 0 [16,3,2,14,17,15,6,7,5,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,2,14,17,15,6,7,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,3,2,14,17,15,6,7,5,8] (maskVertices 15891) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5,8] 8 := by
  apply prefix_safe_branch 16 8 [16,3,2,14,17,15,6,7,5] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,2,14,17,15,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 16 [16,3,2,14,17,15,6,7,5] 9 := by
  apply prefix_safe_branch 16 5 [16,3,2,14,17,15,6,7] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,2,14,17,15,6,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 16 [16,3,2,14,17,15,6,7] 10 := by
  apply prefix_safe_branch 16 7 [16,3,2,14,17,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,2,14,17,15,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,2,14,17,15,6,11,12] 9 := by
  exact prefix_safe_leaf 16 12 [16,3,2,14,17,15,6,11] (maskVertices 14259) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 16 [16,3,2,14,17,15,6,11] 10 := by
  apply prefix_safe_branch 16 11 [16,3,2,14,17,15,6] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,3,2,14,17,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,2,14,17,15,6] 11 := by
  apply prefix_safe_branch 16 6 [16,3,2,14,17,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,2,14,17,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,2,14,17,15] 12 := by
  apply prefix_safe_branch 16 15 [16,3,2,14,17] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,2,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 16 [16,3,2,14,17] 13 := by
  apply prefix_safe_branch 16 17 [16,3,2,14] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,2,14,17] →
        v = 13 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R004_root
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 16 [16,3,2,14] 14 := by
  apply prefix_safe_branch 16 14 [16,3,2] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,2] 15 := by
  apply prefix_safe_branch 16 2 [16,3] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [16,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R005_root
    · subst z
      exact node_19

theorem cert_R031_root : PrefixSafe 16 [16,3] 16 := by
  apply prefix_safe_branch 16 3 [16] 15
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact cert_R015_root

end OPL181
