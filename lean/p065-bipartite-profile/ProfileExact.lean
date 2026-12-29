import ProfileFormula
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

open scoped BigOperators
namespace SparsePartition

theorem low_candidate_realized {k m a : ℕ} {c : ℤ}
    (h : lowCandidate k m a c) : ∃ x : Fin k→ℕ, feasible m a x ∧ score m x=c := by
  classical
  rcases h with ⟨ha,hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
  · refine ⟨fun _=>m, ⟨fun _=>le_rfl, by simp [ha]⟩, ?_⟩
    simp [score,f_full,hc]
  · let t := k-r-1
    change (t=0 → d=0 ∧ e=0) ∧ (t>0 → e<t) ∧
      a=r*m+z+t*d+e ∧ z+t*d+e<m ∧
      c=f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1) at h
    obtain ⟨hzero,hpos,ha,hres,hc⟩ := h
    have het : e≤t := by
      by_cases ht : t=0
      · have := (hzero ht).2; omega
      · exact (hpos (by omega)).le
    let T := Fin r ⊕ (Unit ⊕ (Fin e ⊕ Fin (t-e)))
    let v : T→ℕ := Sum.elim (fun _=>m) (Sum.elim (fun _=>z) (Sum.elim (fun _=>d+1) (fun _=>d)))
    have hcard : Fintype.card (Fin k)=Fintype.card T := by
      simp [T]
      dsimp [t] at *
      omega
    let w : Fin k ≃ T := Fintype.equivOfCardEq hcard
    let x : Fin k→ℕ := v ∘ w
    refine ⟨x, ⟨?_,?_⟩, ?_⟩
    · intro i
      change v (w i)≤m
      generalize w i = a
      rcases a with a|a
      · simp [v]
      rcases a with a|a
      · simp [v]; omega
      rcases a with l|l
      · have hp : e>0 := Nat.zero_lt_of_lt l.isLt
        have hh := he hp
        simp [v]; omega
      · simp [v]; omega
    · change (∑ i, v (w i))=a
      rw [w.sum_comp v]
      change (∑ i : Fin r ⊕ (Unit ⊕ (Fin e ⊕ Fin (t-e))), Sum.elim (fun _=>m) (Sum.elim (fun _=>z) (Sum.elim (fun _=>d+1) (fun _=>d))) i)=a
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_id]
      have heq : e*(d+1)+(t-e)*d=t*d+e := by
        rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.add_right_comm]
        have hh := Nat.mul_le_mul_right d het
        omega
      omega
    · unfold score
      change (∑ i, f m (v (w i)))=c
      rw [w.sum_comp (fun i : T => f m (v i))]
      change (∑ i : Fin r ⊕ (Unit ⊕ (Fin e ⊕ Fin (t-e))), f m ↑((Sum.elim (fun _=>m) (Sum.elim (fun _=>z) (Sum.elim (fun _=>d+1) (fun _=>d))) i : ℕ)))=c
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,f_full,mul_zero,zero_add,one_mul]
      omega

theorem candidate_realized {k m a : ℕ} {c : ℤ} (ha : a≤k*m)
    (h : candidate k m a c) : ∃ x : Fin k→ℕ, feasible m a x ∧ score m x=c := by
  rcases h with h|h
  · exact low_candidate_realized h
  · obtain ⟨x,hf,hs⟩ := low_candidate_realized h
    refine ⟨complement m x, ?_, (complement_score hf.1).trans hs⟩
    have h' := complement_feasible hf
    rwa [Fintype.card_fin,show k*m-(k*m-a)=a by omega] at h'

/-- Exact candidate reduction: the set of optimal costs has a representative
    among the displayed O(m) formula values and all values are feasible. -/
theorem exact_minimum {k m a : ℕ} (hm : m>0) {x : Fin k→ℕ}
    (hx : feasible m a x) :
    ∃ c : ℤ, candidate k m a c ∧
      (∀ d, candidate k m a d → c≤d) ∧
      (∃ y : Fin k→ℕ, feasible m a y ∧ score m y=c) ∧
      ∀ y : Fin k→ℕ, feasible m a y → c≤score m y := by
  obtain ⟨y,hy⟩ := exists_optimal hx
  refine ⟨score m y, candidate_of_optimal hm hy, ?_, ⟨y,hy.1,rfl⟩,hy.2.1⟩
  intro d hd
  have ha : a≤k*m := by simpa using feasible_card hx
  obtain ⟨u,hu,hs⟩ := candidate_realized ha hd
  rw [←hs]
  exact hy.2.1 u hu

/-- Each half orientation has at most one score per exceptional quota z
    (plus a pure allocation when a=k*m). -/
lemma balanced_parameters_unique (t b : ℕ) {d e d' e' : ℕ}
    (h : (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ b=t*d+e)
    (h' : (t=0→d'=0∧e'=0) ∧ (t>0→e'<t) ∧ b=t*d'+e') :
    d=d' ∧ e=e' := by
  by_cases ht : t=0
  · simp [(h.1 ht).1,(h.1 ht).2,(h'.1 ht).1,(h'.1 ht).2]
  · have ht' : t>0 := by omega
    have hd := div_exact ht' (h.2.1 ht') (by simpa [Nat.mul_comm] using h.2.2)
    have hd' := div_exact ht' (h'.2.1 ht') (by simpa [Nat.mul_comm] using h'.2.2)
    have heq : d=d' := hd.symm.trans hd'
    refine ⟨heq,?_⟩
    rw [←heq] at h'
    omega

end SparsePartition
