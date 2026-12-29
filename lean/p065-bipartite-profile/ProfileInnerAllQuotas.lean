import ProfileCostOnlyMinimal

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- The original ordered triple is a permutation of the displayed quota
multiset. This retains the actual left-count vector, not just its score. -/
def innerQuotaShape (m b z : ℕ) (x : Fin 3→ℕ) : Prop :=
  (x 0=m ∧ ((x 1=z ∧ x 2=b-z) ∨ (x 1=b-z ∧ x 2=z))) ∨
  (x 1=m ∧ ((x 0=z ∧ x 2=b-z) ∨ (x 0=b-z ∧ x 2=z))) ∨
  (x 2=m ∧ ((x 0=z ∧ x 1=b-z) ∨ (x 0=b-z ∧ x 1=z)))

lemma innerQuotaShape_cost {m b z : ℕ} {x : Fin 3→ℕ} {p : ℝ}
    (hp : 1≤p) (hz : z≤b/2) (h : innerQuotaShape m b z x) :
    cost m p x=innerPair m b p z := by
  have hcast : ((b-z:ℕ):ℝ)=(b:ℝ)-z := Nat.cast_sub (by omega)
  rcases h with ⟨h0,⟨h1,h2⟩|⟨h1,h2⟩⟩|⟨h1,⟨h0,h2⟩|⟨h0,h2⟩⟩|⟨h2,⟨h0,h1⟩|⟨h0,h1⟩⟩ <;>
    simp [cost,Fin.sum_univ_three,h0,h1,h2,full_cost m hp,innerPair,hcast] <;> ring

/-- Use only feasibility, low orientation and the strict residual mass
lemma for ordinary cost minima, rather than the lexicographic old model. -/
lemma inner_low_shape {m b : ℕ} {x : Fin 3→ℕ} {p : ℝ}
    (hm : 0<m) (hb : b<m) (hp : 1≤p)
    (hx : costOnlyMinimal m (m+b) p x) (hl : lowForm m x) :
    ∃ z≤b/2, innerQuotaShape m b z x ∧ 2*z≤m ∧ 2*(b-z)≤m := by
  classical
  have hsum := hx.1.2
  rw [Fin.sum_univ_three] at hsum
  have H : ∃ i : Fin 3, x i=m := by
    by_contra! hn
    have hS : lowSet m x=Finset.univ := by
      ext i
      simp [mem_lowSet,hn i]
    have hs := costOnly_residual_mass_lt hm hp hx hl
    rw [hS,hx.1.2] at hs
    omega
  obtain ⟨i,hi⟩ := H
  fin_cases i
  · change x 0=m at hi
    have h01 : x 1≠m := by omega
    have h02 : x 2≠m := by omega
    have h1 := (hl 1).resolve_left h01
    have h2 := (hl 2).resolve_left h02
    by_cases h : x 1≤x 2
    · exact ⟨x 1,by omega,Or.inl ⟨hi,Or.inl ⟨rfl,by omega⟩⟩,h1,by omega⟩
    · exact ⟨x 2,by omega,Or.inl ⟨hi,Or.inr ⟨by omega,rfl⟩⟩,h2,by omega⟩
  · change x 1=m at hi
    have h10 : x 0≠m := by omega
    have h12 : x 2≠m := by omega
    have h0 := (hl 0).resolve_left h10
    have h2 := (hl 2).resolve_left h12
    by_cases h : x 0≤x 2
    · exact ⟨x 0,by omega,Or.inr (Or.inl ⟨hi,Or.inl ⟨rfl,by omega⟩⟩),h0,by omega⟩
    · exact ⟨x 2,by omega,Or.inr (Or.inl ⟨hi,Or.inr ⟨by omega,rfl⟩⟩),h2,by omega⟩
  · change x 2=m at hi
    have h20 : x 0≠m := by omega
    have h21 : x 1≠m := by omega
    have h0 := (hl 0).resolve_left h20
    have h1 := (hl 1).resolve_left h21
    by_cases h : x 0≤x 1
    · exact ⟨x 0,by omega,Or.inr (Or.inr ⟨hi,Or.inl ⟨rfl,by omega⟩⟩),h0,by omega⟩
    · exact ⟨x 1,by omega,Or.inr (Or.inr ⟨hi,Or.inr ⟨by omega,rfl⟩⟩),h1,by omega⟩

def innerAllQuotaCondition (m b : ℕ) (hm : 2*b≤m) (p : ℝ) (x : Fin 3→ℕ) : Prop :=
  ∃ z≤b/2, innerThresholdCondition m b hm p z ∧
    (innerQuotaShape m b z x ∨ (m=2*b ∧ innerQuotaShape m b z (complement m x)))

/-- Every original minimizing feasible quota vector: below the exact
even center only the smaller-shore pure-m shape is possible; at that
center its whole complement is also possible. -/
theorem inner_all_quota_iff {m b : ℕ} {p : ℝ} {x : Fin 3→ℕ}
    (hb : 0<b) (hm : 2*b≤m) (hp : 1≤p) (hf : feasible m (m+b) x) :
    costOnlyMinimal m (m+b) p x ↔ innerAllQuotaCondition m b hm p x := by
  have hm0 : 0<m := by omega
  have hbm : b<m := by omega
  have hmin := costOnly_minimum_iff hm0 hp hf
  constructor
  · intro hx
    have hv := hmin.mp hx
    rcases costOnly_low_orientation hp hx with hl|hl
    · obtain ⟨z,hz,hshape,_,_⟩ := inner_low_shape hm0 hbm hp hx hl
      have hc := innerQuotaShape_cost hp hz hshape
      rw [hc] at hv
      exact ⟨z,hz,(inner_minimum_iff hb hm hp hz).mp hv,Or.inl hshape⟩
    · have hx' := costOnly_complement hx
      change costOnlyMinimal m (3*m-(m+b)) p (complement m x) at hx'
      rw [show 3*m-(m+b)=m+(m-b) by omega] at hx'
      obtain ⟨z,hz,hshape,hzlo,hylo⟩ := inner_low_shape hm0
        (show m-b<m by omega) hp hx' hl
      have hc := innerQuotaShape_cost hp hz hshape
      rw [cost_complement hf.1] at hc
      by_cases H : m=2*b
      · have he : m-b=b := by omega
        rw [he] at hz hc hshape
        rw [hc] at hv
        exact ⟨z,hz,(inner_minimum_iff hb hm hp hz).mp hv,Or.inr ⟨H,hshape⟩⟩
      · have hsum : z+((m-b)-z)=m-b := by omega
        obtain ⟨u,v,hu,hv',hs,hlt⟩ := inter_trim_pair hp hzlo hylo
          (b:=b) (by omega)
        have hcast : (((m-b)-z:ℕ):ℝ)=((m-b:ℕ):ℝ)-z := Nat.cast_sub (by omega)
        have he : innerPair m (m-b:ℕ) p z=F m p z+F m p ((m-b)-z:ℕ) := by
          unfold innerPair
          rw [hcast]
        rw [hc,he] at hv
        have hyc : candidate p 3 m (m+b) (F m p u+F m p v) :=
          Or.inl ((inter_low_pair_row hm0 hbm).mp ⟨u,v,hu,hv',hs,rfl⟩)
        obtain ⟨y,hy,hycost⟩ := candidate_realized hp (by omega : m+b≤3*m) hyc
        have H' := hx.2 y hy
        rw [hycost,hc,he] at H'
        exact False.elim ((not_lt_of_ge H') hlt)
  · rintro ⟨z,hz,ht,hshape|⟨hcenter,hshape⟩⟩
    · have hc := innerQuotaShape_cost hp hz hshape
      apply hmin.mpr
      rw [hc]
      exact (inner_minimum_iff hb hm hp hz).mpr ht
    · have hc := innerQuotaShape_cost hp hz hshape
      rw [cost_complement hf.1] at hc
      apply hmin.mpr
      rw [hc]
      exact (inner_minimum_iff hb hm hp hz).mpr ht

/-- Complete iff for every original balanced assignment via its actual
smaller-shore per-part cardinalities, not just selected normal forms. -/
theorem inner_all_original_partitions {m b : ℕ} {p : ℝ}
    (hb : 0<b) (hm : 2*b≤m) (hp : 1≤p)
    (q : Fin (m+b) ⊕ Fin (3*m-(m+b))→Fin 3) (hq : balanced m q) :
    let G := completeBipartiteGraph (Fin (m+b)) (Fin (3*m-(m+b)))
    (∀ t : Fin (m+b) ⊕ Fin (3*m-(m+b))→Fin 3, balanced m t →
        graphCost p G q ≤ graphCost p G t) ↔
    innerAllQuotaCondition m b hm p (leftCount q) := by
  have hf : feasible m (m+b) (leftCount q) := by simpa using (complete_quota q m hq).1
  rw [←inner_all_quota_iff hb hm hp hf]
  constructor
  · intro h
    refine ⟨hf,?_⟩
    intro y hy
    obtain ⟨t,ht,hty,_⟩ := quota_balanced hy
    have H := h t ht
    simpa only [complete_cost p q m hq,complete_cost p t m ht,hty] using H
  · intro h t ht
    rw [complete_cost p q m hq,complete_cost p t m ht]
    exact h.2 _ (by simpa using (complete_quota t m ht).1)

#print axioms innerQuotaShape_cost
#print axioms inner_low_shape
#print axioms inner_all_quota_iff
#print axioms inner_all_original_partitions
#check inner_all_original_partitions
end
end SparsePartition.RealPower
