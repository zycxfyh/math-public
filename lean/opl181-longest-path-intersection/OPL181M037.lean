import OPL181PrefixSafe
import OPL181M007
import OPL181M006
import OPL181M005
import OPL181M020
import OPL181M036

namespace OPL181

private theorem node_1 : PrefixSafe 11 [11,6,7,5,15,17,13,1,0] 9 := by
  exact prefix_safe_leaf 11 0 [11,6,7,5,15,17,13,1] (maskVertices 87837) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_2 : PrefixSafe 11 [11,6,7,5,15,17,13,1,9] 9 := by
  exact prefix_safe_leaf 11 9 [11,6,7,5,15,17,13,1] (maskVertices 87837) 26 9
    (by decide) (by decide) (by decide) (by decide)

private theorem node_3 : PrefixSafe 11 [11,6,7,5,15,17,13,1] 10 := by
  apply prefix_safe_branch 11 1 [11,6,7,5,15,17,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (1 : Vertex), v ∉ [11,6,7,5,15,17,13,1] →
        v = 0 ∨ v = 9 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_1
    · subst z
      exact node_2

private theorem node_4 : PrefixSafe 11 [11,6,7,5,15,17,13,4,10,2,3] 7 := by
  exact prefix_safe_leaf 11 3 [11,6,7,5,15,17,13,4,10,2] (maskVertices 69640) 26 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_5 : PrefixSafe 11 [11,6,7,5,15,17,13,4,10,2,14] 7 := by
  exact prefix_safe_leaf 11 14 [11,6,7,5,15,17,13,4,10,2] (maskVertices 17155) 18 7
    (by decide) (by decide) (by decide) (by decide)

private theorem node_6 : PrefixSafe 11 [11,6,7,5,15,17,13,4,10,2] 8 := by
  apply prefix_safe_branch 11 2 [11,6,7,5,15,17,13,4,10] 7
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (2 : Vertex), v ∉ [11,6,7,5,15,17,13,4,10,2] →
        v = 3 ∨ v = 14 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_4
    · subst z
      exact node_5

private theorem node_7 : PrefixSafe 11 [11,6,7,5,15,17,13,4,10,12] 8 := by
  exact prefix_safe_leaf 11 12 [11,6,7,5,15,17,13,4,10] (maskVertices 86799) 26 8
    (by decide) (by decide) (by decide) (by decide)

private theorem node_8 : PrefixSafe 11 [11,6,7,5,15,17,13,4,10] 9 := by
  apply prefix_safe_branch 11 10 [11,6,7,5,15,17,13,4] 8
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (10 : Vertex), v ∉ [11,6,7,5,15,17,13,4,10] →
        v = 2 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_6
    · subst z
      exact node_7

private theorem node_9 : PrefixSafe 11 [11,6,7,5,15,17,13,4] 10 := by
  apply prefix_safe_branch 11 4 [11,6,7,5,15,17,13] 9
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (4 : Vertex), v ∉ [11,6,7,5,15,17,13,4] →
        v = 10 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_8

private theorem node_10 : PrefixSafe 11 [11,6,7,5,15,17,13] 11 := by
  apply prefix_safe_branch 11 13 [11,6,7,5,15,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (13 : Vertex), v ∉ [11,6,7,5,15,17,13] →
        v = 1 ∨ v = 4 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_3
    · subst z
      exact node_9

private theorem node_11 : PrefixSafe 11 [11,6,7,5,15,17,16,3] 10 := by
  exact prefix_safe_leaf 11 3 [11,6,7,5,15,17,16] (maskVertices 30495) 18 10
    (by decide) (by decide) (by decide) (by decide)

private theorem node_12 : PrefixSafe 11 [11,6,7,5,15,17,16] 11 := by
  apply prefix_safe_branch 11 16 [11,6,7,5,15,17] 10
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (16 : Vertex), v ∉ [11,6,7,5,15,17,16] →
        v = 3 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_11

private theorem node_13 : PrefixSafe 11 [11,6,7,5,15,17] 12 := by
  apply prefix_safe_branch 11 17 [11,6,7,5,15] 11
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (17 : Vertex), v ∉ [11,6,7,5,15,17] →
        v = 13 ∨ v = 14 ∨ v = 16 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1|h2
    · subst z
      exact node_10
    · subst z
      exact cert_M005_root
    · subst z
      exact node_12

private theorem node_14 : PrefixSafe 11 [11,6,7,5,15] 13 := by
  apply prefix_safe_branch 11 15 [11,6,7,5] 12
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (15 : Vertex), v ∉ [11,6,7,5,15] →
        v = 17 := by decide
    have h := hlegal z hz hf
    subst z
    exact node_13

private theorem node_15 : PrefixSafe 11 [11,6,7,5] 14 := by
  apply prefix_safe_branch 11 5 [11,6,7] 13
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (5 : Vertex), v ∉ [11,6,7,5] →
        v = 8 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M006_root
    · subst z
      exact node_14

private theorem node_16 : PrefixSafe 11 [11,6,7] 15 := by
  apply prefix_safe_branch 11 7 [11,6] 14
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (7 : Vertex), v ∉ [11,6,7] →
        v = 4 ∨ v = 5 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact cert_M007_root
    · subst z
      exact node_15

private theorem node_17 : PrefixSafe 11 [11,6] 16 := by
  apply prefix_safe_branch 11 6 [11] 15
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (6 : Vertex), v ∉ [11,6] →
        v = 7 ∨ v = 15 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_16
    · subst z
      exact cert_M020_root

theorem cert_M037_root : PrefixSafe 11 [11] 17 := by
  apply prefix_safe_branch 11 11 [] 16
  · decide
  · intro z hz hf
    have hlegal : ∀ v ∈ neighbors (11 : Vertex), v ∉ [11] →
        v = 6 ∨ v = 12 := by decide
    have h := hlegal z hz hf
    rcases h with h0|h1
    · subst z
      exact node_17
    · subst z
      exact cert_M036_root

end OPL181
