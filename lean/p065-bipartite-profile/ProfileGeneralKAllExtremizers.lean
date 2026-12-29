import ProfileGeneralKArgmaxNative
import ProfileRealPowerExtremizers

open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Full original norm extremizer classification in the eventual
general-k regime. At the positive optimum not a single cross edge
may be missing; the complete extremizer has exactly one of the two
last-crossing shore sizes attaining the stated score. -/
theorem generalK_all_norm_extremizers_eventual {k : ℕ} {p : ℝ}
    (hk : 4 ≤ k) (hp : 3 ≤ p) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, ∃ q j c,
      k*q < m ∧ m/2 ≤ j ∧ j ≤ k*q ∧
      generalBalancedScore p m k j ≤ F m p j ∧
      (j < k*q → F m p (j+1:ℕ) ≤ generalBalancedScore p m k (j+1)) ∧
      (∀ b,m/2 ≤ b → b ≤ k*q → generalBalancedScore p m k b ≤ F m p b → b ≤ j) ∧
      c = generalOuterMaximum p k m q j ∧ maximumValue p k m = some c ∧ 0 < c ∧
      (∀ a ≤ k*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G ≤ completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        let b := min a (k*m-a)
        (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
          c^(1/p:ℝ) ≤ graphNorm p G t) ↔
        G = completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧
          (b = j ∨ b = generalCut k q j) ∧ generalOuterScore p k m b = c) ∧
      (∀ a ≤ k*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G ≤ completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
          c^(1/p:ℝ) ≤ graphNorm p G t) →
        let b := min a (k*m-a)
        k*⌊generalUnit k p*(m:ℝ)⌋₊ ≤ b ∧
        (k:ℝ)*generalUnit k p*(m:ℝ)-(k:ℝ) < (b:ℝ) ∧
        (b:ℝ) ≤ (k:ℝ)*generalUnit k p*(m:ℝ)+1) := by
  obtain ⟨N,hN0,hN⟩ := generalK_argmax_eventual hk hp
  refine ⟨max N 2,le_max_right _ _,?_⟩
  intro m hm
  have hm2 : 2 ≤ m := (le_max_right N 2).trans hm
  obtain ⟨q,j,hT,hj0,hj,hB,hNext,hLast,hmax,hclass,hloc⟩ :=
    hN m ((le_max_left N 2).trans hm)
  let c := generalOuterMaximum p k m q j
  have hp1 : 1 ≤ p := by linarith
  have hk1 : 0 < k := by omega
  have hpos : 0 < c := bipartite_maximum_positive hk1 hm2 hp1 hmax
  refine ⟨q,j,c,hT,hj0,hj,hB,hNext,hLast,rfl,hmax,hpos,?_,?_⟩
  · intro a ha G hG
    have H := bipartite_norm_extremizer_iff hk1 hm2 hp1 ha hG hmax
    constructor
    · intro ht
      obtain ⟨hg,hmin⟩ := H.mp ht
      exact ⟨hg,(hclass a ha).mp hmin⟩
    · rintro ⟨hg,hs⟩
      exact H.mpr ⟨hg,(hclass a ha).mpr hs⟩
  · intro a ha G hG hExt
    exact hloc a ha ((bipartite_norm_extremizer_iff hk1 hm2 hp1 ha hG hmax).mp hExt).2

#print axioms generalK_all_norm_extremizers_eventual
end
end SparsePartition.RealPower
