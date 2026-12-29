import ProfileOuterOrdinary

open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Both outer shores in original coordinate labels. The complement
normalization transports ALL ordinary minima, not merely a chosen one. -/
def outerSmallCounts {k : ℕ} (m a : ℕ) (x : Fin k→ℕ) : Fin k→ℕ :=
  if a≤k*m-a then x else complement m x

theorem outer_all_ordinary_both_eventual {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 2≤N ∧ ∀ m≥N, ∀ a≤k*m, min a (k*m-a)≤m →
      let b := min a (k*m-a)
      minimumValue p k m a=some (generalOuterScore p k m b) ∧
        ∀ x : Fin k→ℕ, feasible m a x →
          (costOnlyMinimal m a p x ↔
            (outerRoundedShape b (outerSmallCounts m a x) ∧ generalBalancedScore p m k b≤F m p b) ∨
            (outerSingletonShape b (outerSmallCounts m a x) ∧ F m p b≤generalBalancedScore p m k b)) := by
  obtain ⟨N,hN,h⟩ := outer_all_ordinary_eventual hk hp
  refine ⟨N,hN,?_⟩
  intro m hm a ha hb
  dsimp only
  by_cases hleft : a≤k*m-a
  · rw [min_eq_left hleft] at hb ⊢
    obtain ⟨hv,hq⟩ := h m hm a hb
    refine ⟨hv,?_⟩
    intro x hx
    simpa only [outerSmallCounts,if_pos hleft] using hq x hx
  · rw [min_eq_right (by omega : k*m-a≤a)] at hb ⊢
    obtain ⟨hv,hq⟩ := h m hm (k*m-a) hb
    refine ⟨(general_argmax_flip ha).mpr hv,?_⟩
    intro x hx
    have hy : feasible m (k*m-a) (complement m x) := by
      simpa only [Fintype.card_fin] using complement_feasible hx
    have hi : costOnlyMinimal m a p x ↔ costOnlyMinimal m (k*m-a) p (complement m x) := by
      constructor
      · intro H; simpa only [Fintype.card_fin] using costOnly_complement H
      · intro H
        have H' := costOnly_complement H
        rw [Fintype.card_fin,show k*m-(k*m-a)=a by omega,complement_twice hx.1] at H'
        exact H'
    rw [hi]
    simpa only [outerSmallCounts,if_neg hleft] using hq (complement m x) hy

theorem outer_all_partitions_both_eventual {k : ℕ} {p : ℝ} (hk : 4≤k) (hp : 3≤p) :
    ∃ N : ℕ, 2≤N ∧ ∀ m≥N, ∀ a≤k*m, min a (k*m-a)≤m →
      let b := min a (k*m-a)
      minimumValue p k m a=some (generalOuterScore p k m b) ∧
        ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
          ((∀ w : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m w →
            graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
              graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) w) ↔
            (outerRoundedShape b (outerSmallCounts m a (leftCount q)) ∧ generalBalancedScore p m k b≤F m p b) ∨
            (outerSingletonShape b (outerSmallCounts m a (leftCount q)) ∧ F m p b≤generalBalancedScore p m k b)) := by
  obtain ⟨N,hN,h⟩ := outer_all_ordinary_both_eventual hk hp
  refine ⟨N,hN,?_⟩
  intro m hm a ha hb
  dsimp only
  obtain ⟨hv,hq⟩ := h m hm a ha hb
  refine ⟨hv,?_⟩
  intro q hq'
  have hqf : feasible m a (leftCount q) := by simpa using (complete_quota q m hq').1
  rw [←hq (leftCount q) hqf]
  constructor
  · intro H
    refine ⟨hqf,?_⟩
    intro x hx
    obtain ⟨w,hw,hwx,_⟩ := quota_balanced hx
    simpa only [complete_cost p q m hq',complete_cost p w m hw,hwx] using H w hw
  · intro H w hw
    rw [complete_cost p q m hq',complete_cost p w m hw]
    exact H.2 _ (by simpa using (complete_quota w m hw).1)

#print axioms outer_all_ordinary_both_eventual
#print axioms outer_all_partitions_both_eventual
end
end SparsePartition.RealPower
