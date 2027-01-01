import OPL181PrefixSafe
import OPL181M004
import OPL181M003

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,2,3] 7 := by
  exact prefix_safe_leaf 11 3 [11,6,7,5,8,9,1,0,14,2] (maskVertices 242712) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,2,10] 7 := by
  exact prefix_safe_leaf 11 10 [11,6,7,5,8,9,1,0,14,2] (maskVertices 242712) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,2] 8 := by
  apply prefix_safe_branch 11 2 [11,6,7,5,8,9,1,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,2] →
        v = 3 ∨ v = 10 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3,12] 2 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3] (maskVertices 4096) 2 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3,16] 2 := by
  exact prefix_safe_leaf 11 16 [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3] (maskVertices 65536) 26 2
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3] 3 := by
  apply prefix_safe_branch 11 3 [11,6,7,5,8,9,1,0,14,17,13,4,10,2] 2
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,13,4,10,2,3] →
        v = 12 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10,2] 4 := by
  apply prefix_safe_branch 11 2 [11,6,7,5,8,9,1,0,14,17,13,4,10] 3
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,13,4,10,2] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_6

private theorem node_8 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10,12] 4 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,8,9,1,0,14,17,13,4,10] (maskVertices 69644) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4,10] 5 := by
  apply prefix_safe_branch 11 10 [11,6,7,5,8,9,1,0,14,17,13,4] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_7
    · subst z
      exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13,4] 6 := by
  apply prefix_safe_branch 11 4 [11,6,7,5,8,9,1,0,14,17,13] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,13,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,13] 7 := by
  apply prefix_safe_branch 11 13 [11,6,7,5,8,9,1,0,14,17] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,13] →
        v = 4 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,15] 7 := by
  exact prefix_safe_leaf 11 15 [11,6,7,5,8,9,1,0,14,17] (maskVertices 32768) 9 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_13 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,16,3] 6 := by
  exact prefix_safe_leaf 11 3 [11,6,7,5,8,9,1,0,14,17,16] (maskVertices 13340) 9 6
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17,16] 7 := by
  apply prefix_safe_branch 11 16 [11,6,7,5,8,9,1,0,14,17] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14,17] 8 := by
  apply prefix_safe_branch 11 17 [11,6,7,5,8,9,1,0,14] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_11
    · subst z
      exact node_12
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,7,5,8,9,1,0,14] 9 := by
  apply prefix_safe_branch 11 14 [11,6,7,5,8,9,1,0] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [11,6,7,5,8,9,1,0,14] →
        v = 2 ∨ v = 17 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 11 [11,6,7,5,8,9,1,0] 10 := by
  apply prefix_safe_branch 11 0 [11,6,7,5,8,9,1] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (0 : Vertex), v ∉ [11,6,7,5,8,9,1,0] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_16

private theorem node_18 : PrefixSafe 11 [11,6,7,5,8,9,1] 11 := by
  apply prefix_safe_branch 11 1 [11,6,7,5,8,9] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,7,5,8,9,1] →
        v = 0 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact cert_M003_root

private theorem node_19 : PrefixSafe 11 [11,6,7,5,8,9] 12 := by
  apply prefix_safe_branch 11 9 [11,6,7,5,8] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (9 : Vertex), v ∉ [11,6,7,5,8,9] →
        v = 1 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_18

theorem cert_M006_root : PrefixSafe 11 [11,6,7,5,8] 13 := by
  apply prefix_safe_branch 11 8 [11,6,7,5] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [11,6,7,5,8] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M004_root
    · subst z
      exact node_19

end OPL181
