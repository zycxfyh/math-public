import OPL181PrefixSafe
import OPL181K009
import OPL181K008
import OPL181K017
import OPL181K016

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,14,2,3] 12 := by
  exact prefix_safe_leaf 9 3 [9,1,0,14,2] (maskVertices 245240) 32 12
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,14,2,10,4] 11 := by
  exact prefix_safe_leaf 9 4 [9,1,0,14,2,10] (maskVertices 244216) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,14,2,10,12,3,16,17,13] 7 := by
  exact prefix_safe_leaf 9 13 [9,1,0,14,2,10,12,3,16,17] (maskVertices 43504) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,14,2,10,12,3,16,17,15] 7 := by
  exact prefix_safe_leaf 9 15 [9,1,0,14,2,10,12,3,16,17] (maskVertices 43504) 32 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 9 [9,1,0,14,2,10,12,3,16,17] 8 := by
  apply prefix_safe_branch 9 17 [9,1,0,14,2,10,12,3,16] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,14,2,10,12,3,16,17] →
        v = 13 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,0,14,2,10,12,3,16] 9 := by
  apply prefix_safe_branch 9 16 [9,1,0,14,2,10,12,3] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,14,2,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,14,2,10,12,3] 10 := by
  apply prefix_safe_branch 9 3 [9,1,0,14,2,10,12] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,14,2,10,12,3] →
        v = 16 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 9 [9,1,0,14,2,10,12,11] 10 := by
  exact prefix_safe_leaf 9 11 [9,1,0,14,2,10,12] (maskVertices 240120) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,0,14,2,10,12] 11 := by
  apply prefix_safe_branch 9 12 [9,1,0,14,2,10] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,14,2,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 9 [9,1,0,14,2,10] 12 := by
  apply prefix_safe_branch 9 10 [9,1,0,14,2] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,14,2,10] →
        v = 4 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_2
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,0,14,2] 13 := by
  apply prefix_safe_branch 9 2 [9,1,0,14] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,0,14] 14 := by
  apply prefix_safe_branch 9 14 [9,1,0] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_11
    · subst z
      exact cert_K008_root

private theorem node_13 : PrefixSafe 9 [9,1,0] 15 := by
  apply prefix_safe_branch 9 0 [9,1] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K009_root
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,1,13,17,15,5] 12 := by
  exact prefix_safe_leaf 9 5 [9,1,13,17,15] (maskVertices 89597) 32 12
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 9 [9,1,13,17,15,6] 12 := by
  exact prefix_safe_leaf 9 6 [9,1,13,17,15] (maskVertices 89597) 32 12
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 9 [9,1,13,17,15] 13 := by
  apply prefix_safe_branch 9 15 [9,1,13,17] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,1,13,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,13,17,16,3,2] 11 := by
  exact prefix_safe_leaf 9 2 [9,1,13,17,16,3] (maskVertices 56821) 32 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_18 : PrefixSafe 9 [9,1,13,17,16,3,12,10,2,14,0,8,5] 5 := by
  exact prefix_safe_leaf 9 5 [9,1,13,17,16,3,12,10,2,14,0,8] (maskVertices 35056) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,1,13,17,16,3,12,10,2,14,0,8] 6 := by
  apply prefix_safe_branch 9 8 [9,1,13,17,16,3,12,10,2,14,0] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,13,17,16,3,12,10,2,14,0,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

private theorem node_20 : PrefixSafe 9 [9,1,13,17,16,3,12,10,2,14,0] 7 := by
  apply prefix_safe_branch 9 0 [9,1,13,17,16,3,12,10,2,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,1,13,17,16,3,12,10,2,14,0] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

private theorem node_21 : PrefixSafe 9 [9,1,13,17,16,3,12,10,2,14] 8 := by
  apply prefix_safe_branch 9 14 [9,1,13,17,16,3,12,10,2] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,13,17,16,3,12,10,2,14] →
        v = 0 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,1,13,17,16,3,12,10,2] 9 := by
  apply prefix_safe_branch 9 2 [9,1,13,17,16,3,12,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,13,17,16,3,12,10,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_21

private theorem node_23 : PrefixSafe 9 [9,1,13,17,16,3,12,10,4] 9 := by
  exact prefix_safe_leaf 9 4 [9,1,13,17,16,3,12,10] (maskVertices 51701) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_24 : PrefixSafe 9 [9,1,13,17,16,3,12,10] 10 := by
  apply prefix_safe_branch 9 10 [9,1,13,17,16,3,12] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,13,17,16,3,12,10] →
        v = 2 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_22
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 9 [9,1,13,17,16,3,12,11] 10 := by
  exact prefix_safe_leaf 9 11 [9,1,13,17,16,3,12] (maskVertices 52725) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 9 [9,1,13,17,16,3,12] 11 := by
  apply prefix_safe_branch 9 12 [9,1,13,17,16,3] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,13,17,16,3,12] →
        v = 10 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 9 [9,1,13,17,16,3] 12 := by
  apply prefix_safe_branch 9 3 [9,1,13,17,16] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,13,17,16,3] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 9 [9,1,13,17,16] 13 := by
  apply prefix_safe_branch 9 16 [9,1,13,17] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,13,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_27

private theorem node_29 : PrefixSafe 9 [9,1,13,17] 14 := by
  apply prefix_safe_branch 9 17 [9,1,13] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,13,17] →
        v = 14 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact cert_K016_root
    · subst z
      exact node_16
    · subst z
      exact node_28

private theorem node_30 : PrefixSafe 9 [9,1,13] 15 := by
  apply prefix_safe_branch 9 13 [9,1] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,1,13] →
        v = 4 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K017_root
    · subst z
      exact node_29

theorem cert_K024_root : PrefixSafe 9 [9,1] 16 := by
  apply prefix_safe_branch 9 1 [9] 15
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_30

end OPL181
