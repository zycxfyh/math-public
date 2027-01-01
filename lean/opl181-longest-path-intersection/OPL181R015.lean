import OPL181PrefixSafe
import OPL181R014
import OPL181R012
import OPL181R013

namespace OPL181

private theorem node_1 : PrefixSafe 16 [16,3,12,11,6,7,4] 11 := by
  exact prefix_safe_leaf 16 4 [16,3,12,11,6,7] (maskVertices 190263) 18 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,1,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,7,5,8,0,1] (maskVertices 512) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,1,13] 7 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,7,5,8,0,1] (maskVertices 189460) 17 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,7,5,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,14,2] 7 := by
  exact prefix_safe_leaf 16 2 [16,3,12,11,6,7,5,8,0,14] (maskVertices 173590) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,14,17] 7 := by
  exact prefix_safe_leaf 16 17 [16,3,12,11,6,7,5,8,0,14] (maskVertices 173590) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0,14] 8 := by
  apply prefix_safe_branch 16 14 [16,3,12,11,6,7,5,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [16,3,12,11,6,7,5,8,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 16 [16,3,12,11,6,7,5,8,0] 9 := by
  apply prefix_safe_branch 16 0 [16,3,12,11,6,7,5,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,11,6,7,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 16 [16,3,12,11,6,7,5,8,9] 9 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,7,5,8] (maskVertices 189975) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 16 [16,3,12,11,6,7,5,8] 10 := by
  apply prefix_safe_branch 16 8 [16,3,12,11,6,7,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,11,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 16 [16,3,12,11,6,7,5,15,17,13] 8 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,7,5,15,17] (maskVertices 26391) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 16 [16,3,12,11,6,7,5,15,17,14] 8 := by
  exact prefix_safe_leaf 16 14 [16,3,12,11,6,7,5,15,17] (maskVertices 26391) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 16 [16,3,12,11,6,7,5,15,17] 9 := by
  apply prefix_safe_branch 16 17 [16,3,12,11,6,7,5,15] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [16,3,12,11,6,7,5,15,17] →
        v = 13 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 16 [16,3,12,11,6,7,5,15] 10 := by
  apply prefix_safe_branch 16 15 [16,3,12,11,6,7,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,11,6,7,5,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 16 [16,3,12,11,6,7,5] 11 := by
  apply prefix_safe_branch 16 5 [16,3,12,11,6,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,11,6,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 16 [16,3,12,11,6,7] 12 := by
  apply prefix_safe_branch 16 7 [16,3,12,11,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [16,3,12,11,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 16 [16,3,12,11,6,15,5,8,0,1,9] 7 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,15,5,8,0,1] (maskVertices 512) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 16 [16,3,12,11,6,15,5,8,0,1,13] 7 := by
  exact prefix_safe_leaf 16 13 [16,3,12,11,6,15,5,8,0,1] (maskVertices 156820) 17 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 16 [16,3,12,11,6,15,5,8,0,1] 8 := by
  apply prefix_safe_branch 16 1 [16,3,12,11,6,15,5,8,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [16,3,12,11,6,15,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_18

private theorem node_20 : PrefixSafe 16 [16,3,12,11,6,15,5,8,0,14] 8 := by
  exact prefix_safe_leaf 16 14 [16,3,12,11,6,15,5,8,0] (maskVertices 157334) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_21 : PrefixSafe 16 [16,3,12,11,6,15,5,8,0] 9 := by
  apply prefix_safe_branch 16 0 [16,3,12,11,6,15,5,8] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [16,3,12,11,6,15,5,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_19
    · subst z
      exact node_20

private theorem node_22 : PrefixSafe 16 [16,3,12,11,6,15,5,8,9] 9 := by
  exact prefix_safe_leaf 16 9 [16,3,12,11,6,15,5,8] (maskVertices 157335) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 16 [16,3,12,11,6,15,5,8] 10 := by
  apply prefix_safe_branch 16 8 [16,3,12,11,6,15,5] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [16,3,12,11,6,15,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 16 [16,3,12,11,6,15,5] 11 := by
  apply prefix_safe_branch 16 5 [16,3,12,11,6,15] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [16,3,12,11,6,15,5] →
        v = 7 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R012_root
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 16 [16,3,12,11,6,15] 12 := by
  apply prefix_safe_branch 16 15 [16,3,12,11,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [16,3,12,11,6,15] →
        v = 5 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact cert_R013_root

private theorem node_26 : PrefixSafe 16 [16,3,12,11,6] 13 := by
  apply prefix_safe_branch 16 6 [16,3,12,11] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [16,3,12,11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 16 [16,3,12,11] 14 := by
  apply prefix_safe_branch 16 11 [16,3,12] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [16,3,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_26

theorem cert_R015_root : PrefixSafe 16 [16,3,12] 15 := by
  apply prefix_safe_branch 16 12 [16,3] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [16,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_R014_root
    · subst z
      exact node_27

end OPL181
