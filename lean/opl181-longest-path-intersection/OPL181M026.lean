import OPL181PrefixSafe
import OPL181M021
import OPL181M022
import OPL181M023
import OPL181M024

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15,6] 8 := by
  exact prefix_safe_leaf 11 6 [11,12,3,2,10,4,7,5,15] (maskVertices 64) 0 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15,17,13] 7 := by
  exact prefix_safe_leaf 11 13 [11,12,3,2,10,4,7,5,15,17] (maskVertices 25347) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15,17,14] 7 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,7,5,15,17] (maskVertices 25347) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15,17,16] 7 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,7,5,15,17] (maskVertices 65536) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15,17] 8 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,7,5,15] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,7,5,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_2
    · subst z
      exact node_3
    · subst z
      exact node_4

private theorem node_6 : PrefixSafe 11 [11,12,3,2,10,4,7,5,15] 9 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,7,5] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,7,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,12,3,2,10,4,7,5] 10 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,7] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M021_root
    · subst z
      exact node_6

private theorem node_8 : PrefixSafe 11 [11,12,3,2,10,4,7] 11 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,10,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,10,4,7] →
        v = 5 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact cert_M022_root

private theorem node_9 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17,14] 2 := by
  exact prefix_safe_leaf 11 14 [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17] (maskVertices 16384) 0 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_11 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17] 3 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,13,1,0,8,5,7,6,15] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5,7,6,15,17] →
        v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_9
    · subst z
      exact node_10

private theorem node_12 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7,6,15] 4 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,1,0,8,5,7,6] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5,7,6,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7,6] 5 := by
  apply prefix_safe_branch 11 6 [11,12,3,2,10,4,13,1,0,8,5,7] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5,7,6] →
        v = 15 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_12

private theorem node_14 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,7] 6 := by
  apply prefix_safe_branch 11 7 [11,12,3,2,10,4,13,1,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5,7] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,15,6] 5 := by
  exact prefix_safe_leaf 11 6 [11,12,3,2,10,4,13,1,0,8,5,15] (maskVertices 192) 11 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_16 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,15,17] 5 := by
  exact prefix_safe_leaf 11 17 [11,12,3,2,10,4,13,1,0,8,5,15] (maskVertices 212992) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_17 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5,15] 6 := by
  apply prefix_safe_branch 11 15 [11,12,3,2,10,4,13,1,0,8,5] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_15
    · subst z
      exact node_16

private theorem node_18 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,5] 7 := by
  apply prefix_safe_branch 11 5 [11,12,3,2,10,4,13,1,0,8] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact node_17

private theorem node_19 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8,9] 7 := by
  exact prefix_safe_leaf 11 9 [11,12,3,2,10,4,13,1,0,8] (maskVertices 512) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,8] 8 := by
  apply prefix_safe_branch 11 8 [11,12,3,2,10,4,13,1,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,8] →
        v = 5 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,14,17,15] 6 := by
  exact prefix_safe_leaf 11 15 [11,12,3,2,10,4,13,1,0,14,17] (maskVertices 33760) 18 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_22 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,14,17,16] 6 := by
  exact prefix_safe_leaf 11 16 [11,12,3,2,10,4,13,1,0,14,17] (maskVertices 65536) 26 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,14,17] 7 := by
  apply prefix_safe_branch 11 17 [11,12,3,2,10,4,13,1,0,14] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_22

private theorem node_24 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0,14] 8 := by
  apply prefix_safe_branch 11 14 [11,12,3,2,10,4,13,1,0] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_23

private theorem node_25 : PrefixSafe 11 [11,12,3,2,10,4,13,1,0] 9 := by
  apply prefix_safe_branch 11 0 [11,12,3,2,10,4,13,1] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,12,3,2,10,4,13,1,0] →
        v = 8 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_20
    · subst z
      exact node_24

private theorem node_26 : PrefixSafe 11 [11,12,3,2,10,4,13,1] 10 := by
  apply prefix_safe_branch 11 1 [11,12,3,2,10,4,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,12,3,2,10,4,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_25
    · subst z
      exact cert_M023_root

private theorem node_27 : PrefixSafe 11 [11,12,3,2,10,4,13] 11 := by
  apply prefix_safe_branch 11 13 [11,12,3,2,10,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,12,3,2,10,4,13] →
        v = 1 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_26
    · subst z
      exact cert_M024_root

private theorem node_28 : PrefixSafe 11 [11,12,3,2,10,4] 12 := by
  apply prefix_safe_branch 11 4 [11,12,3,2,10] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,12,3,2,10,4] →
        v = 7 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_8
    · subst z
      exact node_27

theorem cert_M026_root : PrefixSafe 11 [11,12,3,2,10] 13 := by
  apply prefix_safe_branch 11 10 [11,12,3,2] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,12,3,2,10] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_28

end OPL181
