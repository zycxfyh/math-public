import OPL181PrefixSafe
import OPL181M026
import OPL181M025
import OPL181M029

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,14,17,13,1,0] 9 := by
  exact prefix_safe_leaf 11 0 [11,12,3,2,14,17,13,1] (maskVertices 34801) 18 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,14,17,13,1,9,8] 8 := by
  exact prefix_safe_leaf 11 8 [11,12,3,2,14,17,13,1,9] (maskVertices 34289) 11 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,14,17,13,1,9] 9 := by
  apply prefix_safe_branch 11 9 [11,12,3,2,14,17,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,12,3,2,14,17,13,1,9] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_2

private theorem node_4 : PrefixSafe 11 [11,12,3,2,14,17,13,1] 10 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,14,17,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,14,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 11 [11,12,3,2,14,17,13,4,7,5,8] 7 := by
  exact prefix_safe_leaf 11 8 [11,12,3,2,14,17,13,4,7,5] (maskVertices 771) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,12,3,2,14,17,13,4,7,5,15] 7 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,14,17,13,4,7,5] (maskVertices 32832) 9 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 11 [11,12,3,2,14,17,13,4,7,5] 8 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,14,17,13,4,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,14,17,13,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,3,2,14,17,13,4,7,6] 8 := by
  exact prefix_safe_leaf 11 6 [11,12,3,2,14,17,13,4,7] (maskVertices 33635) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,12,3,2,14,17,13,4,7] 9 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,14,17,13,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,14,17,13,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,12,3,2,14,17,13,4,10] 9 := by
  exact prefix_safe_leaf 11 10 [11,12,3,2,14,17,13,4] (maskVertices 1024) 9 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,2,14,17,13,4] 10 := by
  apply prefix_safe_branch 11 4 [11,12,3,2,14,17,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,2,14,17,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,2,14,17,13] 11 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,14,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,14,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,2,14,17,15,5] 10 := by
  exact prefix_safe_leaf 11 5 [11,12,3,2,14,17,15] (maskVertices 10227) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,4] 8 := by
  exact prefix_safe_leaf 11 4 [11,12,3,2,14,17,15,6,7] (maskVertices 10035) 18 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_15 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8,0,1,9] 4 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,14,17,15,6,7,5,8,0,1] (maskVertices 512) 18 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8,0,1,13] 4 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,14,17,15,6,7,5,8,0,1] (maskVertices 9232) 9 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8,0,1] 5 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,14,17,15,6,7,5,8,0] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,14,17,15,6,7,5,8,0,1] →
        v = 9 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8,0] 6 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,14,17,15,6,7,5,8] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,14,17,15,6,7,5,8,0] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8,9] 6 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,14,17,15,6,7,5,8] (maskVertices 9747) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5,8] 7 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,14,17,15,6,7,5] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,14,17,15,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7,5] 8 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,14,17,15,6,7] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,14,17,15,6,7,5] →
        v = 8 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 11 [11,12,3,2,14,17,15,6,7] 9 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,14,17,15,6] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,14,17,15,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_21

private theorem node_23 : PrefixSafe 11 [11,12,3,2,14,17,15,6] 10 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,14,17,15] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,14,17,15,6] →
        v = 7 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,2,14,17,15] 11 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,14,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,14,17,15] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_13
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,2,14,17,16] 11 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,14,17] (maskVertices 65536) 26 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 11 [11,12,3,2,14,17] 12 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,14] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_12
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 11 [11,12,3,2,14] 13 := by
  apply prefix_safe_branch 11 14 [11,12,3,2] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,14] →
        v = 0 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M025_root
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 11 [11,12,3,2] 14 := by
  apply prefix_safe_branch 11 2 [11,12,3] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,12,3,2] →
        v = 10 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M026_root
    · subst z
      exact node_27

private theorem node_29 : PrefixSafe 11 [11,12,3,16] 14 := by
  apply prefix_safe_branch 11 16 [11,12,3] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact cert_M029_root

theorem cert_M035_root : PrefixSafe 11 [11,12,3] 15 := by
  apply prefix_safe_branch 11 3 [11,12] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_28
    · subst z
      exact node_29

end OPL181
