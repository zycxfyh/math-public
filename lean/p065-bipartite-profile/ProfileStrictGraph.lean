import ProfileThreeClosed

open scoped BigOperators
open SimpleGraph
namespace SparsePartition
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

lemma missing_cross {G : SimpleGraph (A ⊕ B)}
    (hle : G≤completeBipartiteGraph A B) (hne : G≠completeBipartiteGraph A B) :
    ∃ a : A, ∃ b : B, ¬G.Adj (.inl a) (.inr b) := by
  classical
  by_contra hn
  have hf : ∀ a : A, ∀ b : B, G.Adj (.inl a) (.inr b) := by
    intro a b
    by_contra h
    exact hn ⟨a,b,h⟩
  apply hne
  apply le_antisymm hle
  intro u v h
  cases u with
  | inl a =>
    cases v with
    | inl a' => simp [completeBipartiteGraph] at h
    | inr b => exact hf a b
  | inr b =>
    cases v with
    | inl a => exact (hf a b).symm
    | inr b' => simp [completeBipartiteGraph] at h

lemma fiber_permute {U : Type*} [Fintype U] (p : U→C) (e : U≃U) (i:C) :
    fiberCount (p ∘ e) i = fiberCount p i := by
  exact Fintype.card_congr (e.subtypeEquiv (fun _=>Iff.rfl))

lemma part_edges_mono {G H : SimpleGraph (A ⊕ B)} (hle : G≤H) (p : A ⊕ B→C) (i:C) :
    partEdges G p i≤partEdges H p i := by
  have h : G.induce {v | p v=i}≤H.induce {v | p v=i} := fun _ _ huv=>hle huv
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono h)

lemma part_edges_strict {G : SimpleGraph (A ⊕ B)} (hle : G≤completeBipartiteGraph A B)
    (p : A ⊕ B→C) (i:C) (a:A) (b:B)
    (ha:p (.inl a)=i) (hb:p (.inr b)=i) (hmiss : ¬G.Adj (.inl a) (.inr b)) :
    partEdges G p i<partEdges (completeBipartiteGraph A B) p i := by
  let u : Fiber p i := ⟨.inl a,ha⟩
  let v : Fiber p i := ⟨.inr b,hb⟩
  have h : G.induce {x | p x=i}≤(completeBipartiteGraph A B).induce {x | p x=i} := fun _ _ huv=>hle huv
  have hsub := SimpleGraph.edgeSet_mono h
  have hgood : s(u,v) ∈ ((completeBipartiteGraph A B).induce {x | p x=i}).edgeSet := by
    change (completeBipartiteGraph A B).Adj (.inl a) (.inr b)
    simp [completeBipartiteGraph]
  have hbad : s(u,v) ∉ (G.induce {x | p x=i}).edgeSet := hmiss
  have hp : (G.induce {x | p x=i}).edgeSet ⊂ ((completeBipartiteGraph A B).induce {x | p x=i}).edgeSet := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro he
    exact hbad (he.symm ▸ hgood)
  exact Set.ncard_lt_ncard hp

/-- Every missing cross edge strictly improves a positive complete
    bipartite partition optimum: move its endpoints into any mixed part
    by independently permuting each shore. -/
theorem strict_missing_cost {G : SimpleGraph (A ⊕ B)} (hle : G≤completeBipartiteGraph A B)
    (hne : G≠completeBipartiteGraph A B) (m : ℕ) (p : A ⊕ B→C)
    (hp : balanced m p) (hpos : 0<graphCost (completeBipartiteGraph A B) p) :
    ∃ p' : A ⊕ B→C, balanced m p' ∧ graphCost G p'<graphCost (completeBipartiteGraph A B) p := by
  classical
  obtain ⟨a,b,hmiss⟩ := missing_cross hle hne
  have hmix : ∃ i, 0<partEdges (completeBipartiteGraph A B) p i := by
    by_contra hn
    have hz : ∀ i, partEdges (completeBipartiteGraph A B) p i=0 := by
      intro i
      by_contra h
      exact hn ⟨i,Nat.pos_of_ne_zero h⟩
    have hzero : graphCost (completeBipartiteGraph A B) p=0 := by simp [graphCost,hz]
    omega
  obtain ⟨i,hi⟩ := hmix
  rw [complete_part_edges] at hi
  have hL : 0<leftCount p i := by
    by_contra hh
    have hz : leftCount p i=0 := by omega
    simp [hz] at hi
  have hR : 0<rightCount p i := by
    by_contra hh
    have hz : rightCount p i=0 := by omega
    simp [hz] at hi
  obtain ⟨vL⟩ := Fintype.card_pos_iff.mp hL
  obtain ⟨vR⟩ := Fintype.card_pos_iff.mp hR
  let eL := Equiv.swap a vL.val
  let eR := Equiv.swap b vR.val
  let p' : A ⊕ B→C := Sum.elim (leftMap p ∘ eL) (rightMap p ∘ eR)
  have hL' : leftCount p'=leftCount p := by
    funext j
    exact fiber_permute (leftMap p) eL j
  have hR' : rightCount p'=rightCount p := by
    funext j
    exact fiber_permute (rightMap p) eR j
  have hp' : balanced m p' := by
    intro j
    rw [part_counts,hL',hR',←part_counts]
    exact hp j
  have hcost : graphCost (completeBipartiteGraph A B) p'=graphCost (completeBipartiteGraph A B) p := by
    unfold graphCost
    apply Finset.sum_congr rfl
    intro j _
    rw [complete_part_edges,complete_part_edges,hL',hR']
  have ha : p' (.inl a)=i := by
    change leftMap p (eL a)=i
    rw [show eL a=vL.val by simp [eL]]
    exact vL.property
  have hb : p' (.inr b)=i := by
    change rightMap p (eR b)=i
    rw [show eR b=vR.val by simp [eR]]
    exact vR.property
  have hstrict := part_edges_strict hle p' i a b ha hb hmiss
  have hsqstrict : (partEdges G p' i:ℤ)^2 < (partEdges (completeBipartiteGraph A B) p' i:ℤ)^2 := by
    have hh := mul_pos (show 0<(partEdges (completeBipartiteGraph A B) p' i:ℤ)-(partEdges G p' i:ℤ) by omega)
      (show 0<(partEdges (completeBipartiteGraph A B) p' i:ℤ)+(partEdges G p' i:ℤ) by omega)
    nlinarith only [hh]
  have hsum : graphCost G p'<graphCost (completeBipartiteGraph A B) p' := by
    unfold graphCost
    apply Finset.sum_lt_sum
    · intro j _
      have hle' := part_edges_mono hle p' j
      have hh := mul_nonneg
        (show 0≤(partEdges (completeBipartiteGraph A B) p' j:ℤ)-(partEdges G p' j:ℤ) by omega)
        (show 0≤(partEdges (completeBipartiteGraph A B) p' j:ℤ)+(partEdges G p' j:ℤ) by omega)
      nlinarith only [hh]
    · exact ⟨i,Finset.mem_univ i,hsqstrict⟩
  rw [hcost] at hsum
  exact ⟨p',hp',hsum⟩

/-- At a positive extremal value of the bipartite profile, any graph
    attaining the maximum must be the complete bipartite graph on its
    actual shores; its shore-size profile must itself be maximizing. -/
theorem extremizer_complete {k m a : ℕ} {c : ℤ}
    (hk:k>0) (hm:m>0) (ha:a≤k*m)
    {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hle : G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)))
    (hc : maximumValue k m=some c) (hpos:0<c)
    (hExt : ∀ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p→c≤graphCost G p) :
    G=completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧ minimumValue k m a=some c := by
  obtain ⟨d,hd,⟨p,hp,hpc⟩,_⟩ := native_minimum hk hm ha
  have hmem : d∈maxValues k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
  have hdle := (List.max?_eq_some_iff.mp hc).2 d hmem
  have hpd : c≤d := by
    have h := (hExt p hp).trans (graphCost_mono hle p)
    simpa [hpc] using h
  have heq : d=c := le_antisymm hdle hpd
  rw [heq] at hd hpc
  refine ⟨?_,hd⟩
  by_contra hn
  obtain ⟨q,hq,hstrict⟩ := strict_missing_cost hle hn m p hp (by simpa [hpc] using hpos)
  rw [hpc] at hstrict
  exact (not_lt_of_ge (hExt q hq)) hstrict

end SparsePartition
