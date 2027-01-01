import OPL181PrefixSafe
import OPL181K001
import OPL181K002
import OPL181K004
import OPL181K006

namespace OPL181

private theorem node_1 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2,14,17,13] 4 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,7,4,10,12,3,2,14,17] (maskVertices 8192) 5 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2,14,17,15] 4 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,4,10,12,3,2,14,17] (maskVertices 34880) 32 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2,14,17,16] 4 := by
  exact prefix_safe_leaf 9 16 [9,1,0,8,5,7,4,10,12,3,2,14,17] (maskVertices 65536) 26 4
    (by decide) (by decide) (by decide) (by decide)

private theorem node_4 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2,14,17] 5 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,4,10,12,3,2,14] 4
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3,2,14,17] →
        v = 13 ∨ v = 15 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_1
    · subst z
      exact node_2
    · subst z
      exact node_3

private theorem node_5 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2,14] 6 := by
  apply prefix_safe_branch 9 14 [9,1,0,8,5,7,4,10,12,3,2] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (14 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3,2,14] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_4

private theorem node_6 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,2] 7 := by
  apply prefix_safe_branch 9 2 [9,1,0,8,5,7,4,10,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3,2] →
        v = 14 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_5

private theorem node_7 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,16,17,13] 5 := by
  exact prefix_safe_leaf 9 13 [9,1,0,8,5,7,4,10,12,3,16,17] (maskVertices 8192) 5 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,16,17,14] 5 := by
  exact prefix_safe_leaf 9 14 [9,1,0,8,5,7,4,10,12,3,16,17] (maskVertices 16388) 9 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_9 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,16,17,15] 5 := by
  exact prefix_safe_leaf 9 15 [9,1,0,8,5,7,4,10,12,3,16,17] (maskVertices 34880) 32 5
    (by decide) (by decide) (by decide) (by decide)

private theorem node_10 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,16,17] 6 := by
  apply prefix_safe_branch 9 17 [9,1,0,8,5,7,4,10,12,3,16] 5
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3,16,17] →
        v = 13 ∨ v = 14 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_7
    · subst z
      exact node_8
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3,16] 7 := by
  apply prefix_safe_branch 9 16 [9,1,0,8,5,7,4,10,12,3] 6
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3,16] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_10

private theorem node_12 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,3] 8 := by
  apply prefix_safe_branch 9 3 [9,1,0,8,5,7,4,10,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (3 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,3] →
        v = 2 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_11

private theorem node_13 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,11,6] 7 := by
  exact prefix_safe_leaf 9 6 [9,1,0,8,5,7,4,10,12,11] (maskVertices 254028) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_14 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12,11] 8 := by
  apply prefix_safe_branch 9 11 [9,1,0,8,5,7,4,10,12] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12,11] →
        v = 6 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 9 [9,1,0,8,5,7,4,10,12] 9 := by
  apply prefix_safe_branch 9 12 [9,1,0,8,5,7,4,10] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (12 : Vertex), v ∉ [9,1,0,8,5,7,4,10,12] →
        v = 3 ∨ v = 11 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_12
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 9 [9,1,0,8,5,7,4,10] 10 := by
  apply prefix_safe_branch 9 10 [9,1,0,8,5,7,4] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [9,1,0,8,5,7,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_K001_root
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 9 [9,1,0,8,5,7,4] 11 := by
  apply prefix_safe_branch 9 4 [9,1,0,8,5,7] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [9,1,0,8,5,7,4] →
        v = 10 ∨ v = 13 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact cert_K002_root

private theorem node_18 : PrefixSafe 9 [9,1,0,8,5,7] 12 := by
  apply prefix_safe_branch 9 7 [9,1,0,8,5] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [9,1,0,8,5,7] →
        v = 4 ∨ v = 6 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact cert_K004_root

private theorem node_19 : PrefixSafe 9 [9,1,0,8,5] 13 := by
  apply prefix_safe_branch 9 5 [9,1,0,8] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [9,1,0,8,5] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_18
    · subst z
      exact cert_K006_root

theorem cert_K009_root : PrefixSafe 9 [9,1,0,8] 14 := by
  apply prefix_safe_branch 9 8 [9,1,0] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (8 : Vertex), v ∉ [9,1,0,8] →
        v = 5 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_19

end OPL181
