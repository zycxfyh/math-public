import OPL181PrefixSafe
import OPL181K024
import OPL181K019
import OPL181K018
import OPL181K020
import OPL181K022
import OPL181K023

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,2,14,17,15] 5 := by
  exact prefix_safe_leaf 9 15 [9,8,0,1,13,4,10,12,3,2,14,17] (maskVertices 35040) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,2,14,17,16] 5 := by
  exact prefix_safe_leaf 9 16 [9,8,0,1,13,4,10,12,3,2,14,17] (maskVertices 65536) 26 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,2,14,17] 6 := by
  apply prefix_safe_branch 9 17 [9,8,0,1,13,4,10,12,3,2,14] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3,2,14,17] →
        v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,2,14] 7 := by
  apply prefix_safe_branch 9 14 [9,8,0,1,13,4,10,12,3,2] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3,2,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_3

private theorem node_5 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,2] 8 := by
  apply prefix_safe_branch 9 2 [9,8,0,1,13,4,10,12,3] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,16,17,14] 6 := by
  exact prefix_safe_leaf 9 14 [9,8,0,1,13,4,10,12,3,16,17] (maskVertices 16388) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_7 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,16,17,15] 6 := by
  exact prefix_safe_leaf 9 15 [9,8,0,1,13,4,10,12,3,16,17] (maskVertices 35040) 32 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,16,17] 7 := by
  apply prefix_safe_branch 9 17 [9,8,0,1,13,4,10,12,3,16] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3,16,17] →
        v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3,16] 8 := by
  apply prefix_safe_branch 9 16 [9,8,0,1,13,4,10,12,3] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 9 [9,8,0,1,13,4,10,12,3] 9 := by
  apply prefix_safe_branch 9 3 [9,8,0,1,13,4,10,12] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,8,0,1,13,4,10,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_5
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,8,0,1,13,4,10,12,11] 9 := by
  exact prefix_safe_leaf 9 11 [9,8,0,1,13,4,10,12] (maskVertices 248044) 32 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 9 [9,8,0,1,13,4,10,12] 10 := by
  apply prefix_safe_branch 9 12 [9,8,0,1,13,4,10] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,8,0,1,13,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_10
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,8,0,1,13,4,10] 11 := by
  apply prefix_safe_branch 9 10 [9,8,0,1,13,4] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,8,0,1,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K018_root
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 9 [9,8,0,1,13,4] 12 := by
  apply prefix_safe_branch 9 4 [9,8,0,1,13] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,8,0,1,13,4] →
        v = 7 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K019_root
    · subst z
      exact node_13

private theorem node_15 : PrefixSafe 9 [9,8,0,1,13] 13 := by
  apply prefix_safe_branch 9 13 [9,8,0,1] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [9,8,0,1,13] →
        v = 4 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_14
    · subst z
      exact cert_K020_root

private theorem node_16 : PrefixSafe 9 [9,8,0,1] 14 := by
  apply prefix_safe_branch 9 1 [9,8,0] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [9,8,0,1] →
        v = 13 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_15

private theorem node_17 : PrefixSafe 9 [9,8,0] 15 := by
  apply prefix_safe_branch 9 0 [9,8] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [9,8,0] →
        v = 1 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact cert_K022_root

private theorem node_18 : PrefixSafe 9 [9,8,5,15,6,7,4,10] 10 := by
  exact prefix_safe_leaf 9 10 [9,8,5,15,6,7,4] (maskVertices 228367) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_19 : PrefixSafe 9 [9,8,5,15,6,7,4,13] 10 := by
  exact prefix_safe_leaf 9 13 [9,8,5,15,6,7,4] (maskVertices 228367) 32 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_20 : PrefixSafe 9 [9,8,5,15,6,7,4] 11 := by
  apply prefix_safe_branch 9 4 [9,8,5,15,6,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,8,5,15,6,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact node_19

private theorem node_21 : PrefixSafe 9 [9,8,5,15,6,7] 12 := by
  apply prefix_safe_branch 9 7 [9,8,5,15,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,8,5,15,6,7] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_20

private theorem node_22 : PrefixSafe 9 [9,8,5,15,6,11,12] 11 := by
  exact prefix_safe_leaf 9 12 [9,8,5,15,6,11] (maskVertices 226463) 26 11
    (by decide) (by decide) (by decide) (by decide)

private theorem node_23 : PrefixSafe 9 [9,8,5,15,6,11] 12 := by
  apply prefix_safe_branch 9 11 [9,8,5,15,6] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,8,5,15,6,11] →
        v = 12 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_22

private theorem node_24 : PrefixSafe 9 [9,8,5,15,6] 13 := by
  apply prefix_safe_branch 9 6 [9,8,5,15] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [9,8,5,15,6] →
        v = 7 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_21
    · subst z
      exact node_23

private theorem node_25 : PrefixSafe 9 [9,8,5,15,17] 13 := by
  exact prefix_safe_leaf 9 17 [9,8,5,15] (maskVertices 228575) 32 13
    (by decide) (by decide) (by decide) (by decide)

private theorem node_26 : PrefixSafe 9 [9,8,5,15] 14 := by
  apply prefix_safe_branch 9 15 [9,8,5] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [9,8,5,15] →
        v = 6 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_24
    · subst z
      exact node_25

private theorem node_27 : PrefixSafe 9 [9,8,5] 15 := by
  apply prefix_safe_branch 9 5 [9,8] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K023_root
    · subst z
      exact node_26

private theorem node_28 : PrefixSafe 9 [9,8] 16 := by
  apply prefix_safe_branch 9 8 [9] 15
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,8] →
        v = 0 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact node_27

theorem cert_K025_root : PrefixSafe 9 [9] 17 := by
  apply prefix_safe_branch 9 9 [] 16
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [9] →
        v = 1 ∨ v = 8 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K024_root
    · subst z
      exact node_28

end OPL181
