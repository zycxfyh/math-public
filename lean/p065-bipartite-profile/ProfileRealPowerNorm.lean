import ProfileRealPowerInteger

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

noncomputable def graphNorm (p : ℝ) (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) : ℝ :=
  graphCost p G q ^ (1/p)

lemma graphCost_nonneg (p : ℝ) (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) :
    0≤graphCost p G q := by
  unfold graphCost
  exact Finset.sum_nonneg (fun i _=>Real.rpow_nonneg (by positivity) _)

lemma norm_le_iff {p c : ℝ} (hp : 1≤p) (hc : 0≤c)
    (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) :
    graphNorm p G q≤c^(1/p) ↔ graphCost p G q≤c :=
  Real.rpow_le_rpow_iff (graphCost_nonneg p G q) hc (by positivity : 0<1/p)

lemma le_norm_iff {p c : ℝ} (hp : 1≤p) (hc : 0≤c)
    (G : SimpleGraph (A ⊕ B)) (q : A ⊕ B→C) :
    c^(1/p)≤graphNorm p G q ↔ c≤graphCost p G q :=
  Real.rpow_le_rpow_iff hc (graphCost_nonneg p G q) (by positivity : 0<1/p)

theorem strict_missing_cost {p : ℝ} {G : SimpleGraph (A ⊕ B)} (hexp : 1≤p)
    (hle : G≤completeBipartiteGraph A B) (hne : G≠completeBipartiteGraph A B)
    (m : ℕ) (q : A ⊕ B→C) (hq : balanced m q)
    (hpos : 0<graphCost p (completeBipartiteGraph A B) q) :
    ∃ q' : A ⊕ B→C, balanced m q' ∧
      graphCost p G q'<graphCost p (completeBipartiteGraph A B) q := by
  classical
  obtain ⟨a,b,hmiss⟩ := missing_cross hle hne
  have hm : ∃ i,0<partEdges (completeBipartiteGraph A B) q i := by
    by_contra! h
    have hz : ∀ i, partEdges (completeBipartiteGraph A B) q i=0 := fun i=>Nat.eq_zero_of_le_zero (h i)
    have he : graphCost p (completeBipartiteGraph A B) q=0 := by
      simp [graphCost,hz,Real.zero_rpow (show p≠0 by linarith)]
    linarith
  obtain ⟨i,hi⟩ := hm
  rw [complete_part_edges] at hi
  have hl : 0<leftCount q i := Nat.pos_of_ne_zero (fun h=>by simp [h] at hi)
  have hr : 0<rightCount q i := Nat.pos_of_ne_zero (fun h=>by simp [h] at hi)
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp hl
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hr
  let eL := Equiv.swap a l.val
  let eR := Equiv.swap b r.val
  let q' : A ⊕ B→C := Sum.elim (leftMap q ∘ eL) (rightMap q ∘ eR)
  have hL : leftCount q'=leftCount q := funext (fiber_permute (leftMap q) eL)
  have hR : rightCount q'=rightCount q := funext (fiber_permute (rightMap q) eR)
  have hbal : balanced m q' := by
    intro j; rw [part_counts,hL,hR,←part_counts]; exact hq j
  have hsame : graphCost p (completeBipartiteGraph A B) q'=graphCost p (completeBipartiteGraph A B) q := by
    unfold graphCost
    apply Finset.sum_congr rfl
    intro j _
    rw [complete_part_edges,complete_part_edges,hL,hR]
  have ha : q' (.inl a)=i := by
    change leftMap q (eL a)=i
    rw [show eL a=l.val by simp [eL]]
    exact l.property
  have hb : q' (.inr b)=i := by
    change rightMap q (eR b)=i
    rw [show eR b=r.val by simp [eR]]
    exact r.property
  have hsmall := part_edges_strict hle q' i a b ha hb hmiss
  have hstrict : graphCost p G q'<graphCost p (completeBipartiteGraph A B) q' := by
    unfold graphCost
    apply Finset.sum_lt_sum
    · intro j _
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast part_edges_mono hle q' j) (by linarith)
    · exact ⟨i,Finset.mem_univ i,Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hsmall) (by linarith)⟩
  exact ⟨q',hbal,hstrict.trans_eq hsame⟩

theorem extremizer_complete {k m a : ℕ} {p c : ℝ} (hm : m>0) (hp : 1≤p)
    (ha : a≤k*m) {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hle : G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)))
    (hc : maximumValue p k m=some c) (hpos : 0<c)
    (hExt : ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q→c≤graphCost p G q) :
    G=completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧ minimumValue p k m a=some c := by
  obtain ⟨d,hd,⟨q,hq,hqc⟩,_⟩ := native_minimum hm hp ha
  have hdmem : d∈maxValues p k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
  have hdle := (List.max?_eq_some_iff.mp hc).2 d hdmem
  have hpd : c≤d := ((hExt q hq).trans (graphCost_mono hp hle q)).trans_eq hqc
  have heq := le_antisymm hdle hpd
  rw [heq] at hd hqc
  refine ⟨?_,hd⟩
  by_contra hn
  obtain ⟨v,hv,hstrict⟩ := strict_missing_cost hp hle hn m q hq (by simpa [hqc] using hpos)
  rw [hqc] at hstrict
  exact (not_lt_of_ge (hExt v hv)) hstrict

theorem original_norm_maximum {k m : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p) :
    ∃ c, maximumValue p k m=some c ∧ 0≤c ∧
      (∀ a≤k*m,∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        ∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q ∧ graphNorm p G q≤c^(1/p)) ∧
      (∃ a≤k*m,
        (∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q ∧
          graphNorm p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q=c^(1/p)) ∧
        ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q →
          c^(1/p)≤graphNorm p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q) := by
  obtain ⟨c,hc,hu,⟨a,ha,⟨q,hq,he⟩,hall⟩⟩ := original_bipartite_maximum (k:=k) hm hp
  have hnonneg : 0≤c := (graphCost_nonneg p _ q).trans_eq he
  refine ⟨c,hc,hnonneg,?_,⟨a,ha,⟨q,hq,?_⟩,?_⟩⟩
  · intro b hb G hG
    obtain ⟨v,hv,hle⟩ := hu b hb G hG
    exact ⟨v,hv,(norm_le_iff hp hnonneg G v).mpr hle⟩
  · simp [graphNorm,he]
  · intro v hv
    exact (le_norm_iff hp hnonneg _ v).mpr (hall v hv)

theorem norm_extremizer_complete {k m a : ℕ} {p c : ℝ} (hm : m>0) (hp : 1≤p)
    (ha : a≤k*m) {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hle : G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)))
    (hc : maximumValue p k m=some c) (hpos : 0<c)
    (hExt : ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q→c^(1/p)≤graphNorm p G q) :
    G=completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧ minimumValue p k m a=some c :=
  extremizer_complete hm hp ha hle hc hpos (fun q hq=>(le_norm_iff hp hpos.le G q).mp (hExt q hq))

#print axioms original_norm_maximum
#print axioms norm_extremizer_complete

end SparsePartition.RealPower
