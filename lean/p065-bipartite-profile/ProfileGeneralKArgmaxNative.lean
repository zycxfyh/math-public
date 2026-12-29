import ProfileGeneralKArgmaxTerminal

namespace SparsePartition.RealPower
open SimpleGraph
noncomputable section

theorem general_argmax_native_min_iff {p c:ℝ}{k m a:ℕ}
    (hp:1≤p)(hm:0<m)(ha:a≤k*m)
    (hc:maximumValue p k m=some c) :
    (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
      c≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) t) ↔
      minimumValue p k m a=some c := by
  obtain ⟨d,hd,⟨q,hq,hqc⟩,hall⟩ := native_minimum hm hp ha
  have hdmem : d∈maxValues p k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
  have hdle := (List.max?_eq_some_iff.mp hc).2 d hdmem
  constructor
  · intro h
    have hl := h q hq
    rw [hqc] at hl
    rw [le_antisymm hdle hl] at hd
    exact hd
  · intro h
    have he := Option.some.inj (hd.symm.trans h)
    rw [←he]
    exact hall

/-- All complete bipartite shore sizes that attain the global balanced
partition optimum, and a necessary shore condition for arbitrary attaining
bipartite subgraphs. No assertion that proper subgraphs attain it. -/
theorem generalK_argmax_original_eventual {k:ℕ} {p:ℝ} (hk:4≤k) (hp:3≤p) :
    ∃ N:ℕ, 0<N ∧ ∀ m≥N, ∃ q j C,
      C=generalOuterMaximum p k m q j ∧ maximumValue p k m=some C ∧
      (∀ a≤k*m, let b:=min a (k*m-a)
        (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
          C≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) t) ↔
        (b=j∨b=generalCut k q j) ∧ generalOuterScore p k m b=C) ∧
      (∀ a≤k*m, ∀ G:SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        (∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t → C≤graphCost p G t) →
        let b:=min a (k*m-a)
        ((b=j∨b=generalCut k q j) ∧ generalOuterScore p k m b=C) ∧
        k*⌊generalUnit k p*(m:ℝ)⌋₊≤b ∧
        (k:ℝ)*generalUnit k p*(m:ℝ)-(k:ℝ)<(b:ℝ) ∧
        (b:ℝ)≤(k:ℝ)*generalUnit k p*(m:ℝ)+1) := by
  obtain ⟨N,hN0,hN⟩ := generalK_argmax_eventual hk hp
  refine ⟨N,hN0,?_⟩
  intro m hm
  obtain ⟨q,j,hT,hj0,hj,hB,hNext,hLast,hmax,hclass,hloc⟩ := hN m hm
  let C:=generalOuterMaximum p k m q j
  have hm0:0<m := by omega
  refine ⟨q,j,C,rfl,hmax,?_,?_⟩
  · intro a ha
    exact (general_argmax_native_min_iff (by linarith : 1≤p) hm0 ha hmax).trans (hclass a ha)
  · intro a ha G hG hExt
    have hComplete : ∀ t : Fin a ⊕ Fin (k*m-a) → Fin k, balanced m t →
        C≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) t :=
      fun t ht => (hExt t ht).trans (graphCost_mono (by linarith : 1≤p) hG t)
    have hv := (general_argmax_native_min_iff (by linarith : 1≤p) hm0 ha hmax).1 hComplete
    exact ⟨(hclass a ha).1 hv,hloc a ha hv⟩

#print axioms general_argmax_native_min_iff
#print axioms generalK_argmax_original_eventual
end
end SparsePartition.RealPower
