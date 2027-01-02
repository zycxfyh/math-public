import Q810CrossReach

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

theorem cross_delete_mismatch_iff (G : SimpleGraph V) (A : Finset V)
    (hc : CrossComplete G A) (u v : V) (hu : u ∈ A) (hv : v ∉ A)
    (q : Query V) :
    q ∈ mismatches G (G \ SimpleGraph.edge u v) ↔
      SideMiss G A u v q ∨ SideMiss G (opposite A) v u q := by
  classical
  have huv : u ≠ v := fun e => hv (e ▸ hu)
  constructor
  · intro h
    obtain ⟨hut,hvt⟩ := mismatch_retains_deleted G u v q h
    have hg : connected G q :=
      connected_of_cross_retained G A hc q ⟨u,hut,hu⟩ ⟨v,hvt,hv⟩
    have hn : ¬ connected (G \ SimpleGraph.edge u v) q := by
      intro hyes
      exact (mem_mismatches _ _ q).mp h ⟨fun _ => hyes,fun _ => hg⟩
    let I := (G \ SimpleGraph.edge u v).induce (q.kept : Set V)
    let U : (q.kept : Set V) := ⟨u,hut⟩
    let W : (q.kept : Set V) := ⟨v,hvt⟩
    have hUV : ¬ I.Reachable U W := by
      intro hr
      have allReach (z : (q.kept : Set V)) : I.Reachable z U :=
        (reach_pivot G A hc u v hu hv q hut hvt z).elim id (fun h => h.trans hr.symm)
      exact hn ((allReach ⟨q.left,q.left_mem⟩).trans (allReach ⟨q.right,q.right_mem⟩).symm)
    by_cases he : ∃ x ∈ q.kept, x ≠ u ∧ x ∈ A
    · left
      obtain ⟨x,hxt,hxu,hxA⟩ := he
      have hxv : x ≠ v := fun e => hv (e ▸ hxA)
      have hs : ∀ w ∈ q.kept, w ≠ u → w ≠ v → w ∈ A := by
        intro y hyt hyu hyv
        by_contra hyA
        let X : (q.kept : Set V) := ⟨x,hxt⟩
        let Y : (q.kept : Set V) := ⟨y,hyt⟩
        have h₁ : I.Adj U Y := (adj_after_left (hc u y hu hyA).symm hyu hyv).symm
        have h₂ : I.Adj Y X := adj_after_left (hc x y hxA hyA).symm hyu hyv
        have h₃ : I.Adj X W := adj_after_left (hc x v hxA hv) hxu hxv
        exact hUV (h₁.reachable.trans (h₂.reachable.trans h₃.reachable))
      exact side_miss_of_all_extra G A hc u v hu hv q hut hvt hUV hn hs
    · right
      have hv' : v ∈ opposite A := (mem_opposite A v).mpr hv
      have hu' : u ∉ opposite A := fun h => ((mem_opposite A u).mp h) hu
      have hs : ∀ w ∈ q.kept, w ≠ v → w ≠ u → w ∈ opposite A := by
        intro w hwt _ hwu
        exact (mem_opposite A w).mpr (fun hwA => he ⟨w,hwt,hwu,hwA⟩)
      have hVU : ¬ ((G \ SimpleGraph.edge v u).induce (q.kept : Set V)).Reachable
          ⟨v,hvt⟩ ⟨u,hut⟩ := by
        rw [SimpleGraph.edge_comm v u]
        exact fun hr => hUV hr.symm
      have hn' : ¬ connected (G \ SimpleGraph.edge v u) q := by
        rw [SimpleGraph.edge_comm v u]
        exact hn
      exact side_miss_of_all_extra G (opposite A) (cross_opposite G A hc)
        v u hv' hu' q hvt hut hVU hn' hs
  · intro h
    apply (mem_mismatches _ _ q).mpr
    rcases h with h | h
    · have hg := connected_of_cross_retained G A hc q ⟨u,h.1,hu⟩ ⟨v,h.2.1,hv⟩
      exact fun he => (side_miss_not_connected G A u v huv q h) (he.mp hg)
    · have hg := connected_of_cross_retained G A hc q ⟨u,h.2.1,hu⟩ ⟨v,h.1,hv⟩
      have hn := side_miss_not_connected G (opposite A) v u huv.symm q h
      rw [SimpleGraph.edge_comm v u] at hn
      exact fun he => hn (he.mp hg)

end Q810
