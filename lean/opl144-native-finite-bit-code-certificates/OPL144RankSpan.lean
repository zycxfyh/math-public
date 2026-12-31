import OPL144RankMin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OPL144
open Module Submodule
noncomputable section
variable {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]

def wedge (p q : K × K) : K := p.1*q.2 - p.2*q.1

def extendedSpan (W : Submodule F (K × K)) : Submodule K (K × K) :=
  Submodule.span K (W : Set (K × K))

/-- Elementary two-coordinate collinearity, including a vertical line. -/
theorem wedge_zero_smul {p q : K × K} (hp : p ≠ 0)
    (h : wedge p q = 0) : ∃ c : K, c • p = q := by
  have he : p.1*q.2 = p.2*q.1 := sub_eq_zero.mp h
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := by
      intro hz
      exact hp (Prod.ext h1 hz)
    have hq : q.1 = 0 := by
      apply (mul_eq_zero.mp (show p.2*q.1=0 by simpa [h1] using he.symm)).resolve_left h2
    refine ⟨q.2/p.2,Prod.ext ?_ ?_⟩
    · change q.2/p.2*p.1=q.1
      simp [h1,hq]
    · change q.2/p.2*p.2=q.2
      exact div_mul_cancel₀ _ h2
  · refine ⟨q.1/p.1,Prod.ext ?_ ?_⟩
    · change q.1/p.1*p.1=q.1
      exact div_mul_cancel₀ _ h1
    · change q.1/p.1*p.2=q.2
      field_simp [h1]
      simpa [mul_comm] using he.symm

/-- Native K-span of a pair of vectors with nonzero wedge is the whole plane. -/
theorem extendedSpan_top_of_pair {W : Submodule F (K × K)} {p q : K × K}
    (hp : p ∈ W) (hq : q ∈ W) (hd : wedge p q ≠ 0) :
    extendedSpan W = ⊤ := by
  apply le_antisymm le_top
  intro w _
  have hps : p ∈ extendedSpan W := Submodule.subset_span hp
  have hqs : q ∈ extendedSpan W := Submodule.subset_span hq
  let c : K := (w.1*q.2 - w.2*q.1) / wedge p q
  let d : K := (p.1*w.2 - p.2*w.1) / wedge p q
  have hw : c • p + d • q = w := by
    apply Prod.ext
    · change c*p.1+d*q.1=w.1
      dsimp [c,d]
      field_simp [hd] <;> unfold wedge <;> ring
    · change c*p.2+d*q.2=w.2
      dsimp [c,d]
      field_simp [hd]
      unfold wedge
      ring
  rw [← hw]
  exact (extendedSpan W).add_mem ((extendedSpan W).smul_mem c hps)
    ((extendedSpan W).smul_mem d hqs)

/-- If all vectors have zero wedge with a nonzero p in W, the span is a line. -/
theorem extendedSpan_line {W : Submodule F (K × K)} {p : K × K}
    (hp : p ∈ W) (hn : p ≠ 0) (h : ∀ q ∈ W, wedge p q = 0) :
    extendedSpan W = Submodule.span K {p} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro q hq
    exact Submodule.mem_span_singleton.mpr (wedge_zero_smul hn (h q hq))
  · apply Submodule.span_le.mpr
    intro q hq
    have he : q=p := Set.mem_singleton_iff.mp hq
    subst q
    exact Submodule.subset_span hp

theorem wedge_axis {W : Submodule F (K × K)} (h : firstZero W ∨ secondZero W)
    {p q : K × K} (hp : p ∈ W) (hq : q ∈ W) : wedge p q=0 := by
  rcases h with h|h
  · simp [wedge,h p hp,h q hq]
  · simp [wedge,h p hp,h q hq]

theorem wedge_dim_one {W : Submodule F (K × K)} (h : finrank F W = 1)
    {p q : K × K} (hp : p∈W) (hn : p≠0) (hq : q∈W) : wedge p q=0 := by
  have hw := eq_span_singleton_of_mem_of_finrank_eq_one h hp hn
  rw [hw] at hq
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hq
  rcases zmod2_cases c with rfl|rfl <;> simp [wedge, mul_comm]

/-- The product-injectivity property of the accepted coded subspaces. -/
def CrossInjective (U V : Submodule F K) : Prop :=
  ∀ a∈U, ∀ b∈V, ∀ c∈U, ∀ d∈V,
    a≠0 → b≠0 → c≠0 → d≠0 → a*b=c*d → a=c ∧ b=d

theorem wedge_nonzero_pair {U V : Submodule F K} (hI : CrossInjective U V)
    {W : Submodule F (K × K)} (hW : W ≤ U.prod V)
    (hD : 2 ≤ finrank F W) (h1 : ¬firstZero W) (h2 : ¬secondZero W) :
    ∃ p∈W, ∃ q∈W, wedge p q ≠ 0 := by
  classical
  obtain ⟨p,hp,hp1⟩ : ∃ p∈W, p.1 ≠ 0 := by
    by_contra h
    apply h1
    intro p hp
    by_contra hn
    exact h ⟨p,hp,hn⟩
  have hp0 : p ≠ 0 := fun hh => hp1 (congrArg Prod.fst hh)
  by_cases hp2 : p.2=0
  · obtain ⟨q,hq,hq2⟩ : ∃ q∈W, q.2 ≠ 0 := by
      by_contra h
      apply h2
      intro q hq
      by_contra hn
      exact h ⟨q,hq,hn⟩
    exact ⟨p,hp,q,hq,by simp [wedge,hp2,hp1,hq2]⟩
  · obtain ⟨q,hq,hqn⟩ : ∃ q∈W, q ∉ Submodule.span F {p} := by
      by_contra h
      have hs : W ≤ Submodule.span F {p} := by
        intro q hq
        by_contra hn
        exact h ⟨q,hq,hn⟩
      have hd := Submodule.finrank_mono hs
      rw [finrank_span_singleton hp0] at hd
      omega
    have hq0 : q ≠ 0 := by
      intro h
      exact hqn (by simpa [h] using (Submodule.zero_mem (Submodule.span F {p})))
    refine ⟨p,hp,q,hq,?_⟩
    intro hz
    have he : p.1*q.2 = q.1*p.2 := by
      simpa [wedge,mul_comm] using sub_eq_zero.mp hz
    have hq1 : q.1 ≠ 0 := by
      intro h
      have hq2 : q.2 = 0 := (mul_eq_zero.mp (show p.1*q.2=0 by simpa [h] using he)).resolve_left hp1
      exact hq0 (Prod.ext h hq2)
    have hq2 : q.2 ≠ 0 := by
      intro h
      have e : q.1*p.2=0 := by simpa [h] using he.symm
      exact hq1 ((mul_eq_zero.mp e).resolve_right hp2)
    have hpUV := hW hp
    have hqUV := hW hq
    obtain ⟨ha,hb⟩ := hI p.1 hpUV.1 q.2 hqUV.2 q.1 hqUV.1 p.2 hpUV.2
      hp1 hq2 hq1 hp2 he
    exact hqn (by rw [← Prod.ext ha hb.symm]; exact Submodule.mem_span_singleton_self p)

theorem extendedSpan_rank_formula {U V : Submodule F K} (hI : CrossInjective U V)
    (W : Submodule F (K × K)) (hW : W ≤ U.prod V) :
    finrank K (extendedSpan W) = min (finrank F W) (projectionRank W) := by
  classical
  by_cases h0 : W = ⊥
  · subst W
    have hz : extendedSpan (⊥ : Submodule F (K × K)) = ⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      intro q hq
      have he : q=0 := by simpa using hq
      simp [he]
    rw [hz]
    simp [projectionRank_bot]
  · obtain ⟨p,hp,hp0⟩ : ∃ p∈W, p ≠ 0 := by
      by_contra h
      apply h0
      apply le_antisymm _ bot_le
      intro p hp
      have he : p=0 := by
        by_contra hn
        exact h ⟨p,hp,hn⟩
      simp [he]
    have hD : 0 < finrank F W := by
      by_contra h
      apply h0
      exact (Submodule.finrank_eq_zero.mp (by omega))
    have hP := projectionRank_pos h0
    by_cases hd : finrank F W=1
    · rw [extendedSpan_line hp hp0 (fun q hq => wedge_dim_one hd hp hp0 hq),
        finrank_span_singleton hp0,hd,min_eq_left (by omega)]
    · by_cases hax : firstZero W ∨ secondZero W
      · have hr : projectionRank W=1 := by
          rcases hax with hf|hs
          · by_cases hs : secondZero W
            · simp [projectionRank,hf,hs] at hP
            · simp [projectionRank,hf,hs]
          · by_cases hf : firstZero W
            · simp [projectionRank,hf,hs] at hP
            · simp [projectionRank,hf,hs]
        rw [extendedSpan_line hp hp0 (fun q hq => wedge_axis hax hp hq),
          finrank_span_singleton hp0,hr,min_eq_right (by omega)]
      · have hf : ¬firstZero W := fun h => hax (Or.inl h)
        have hs : ¬secondZero W := fun h => hax (Or.inr h)
        obtain ⟨a,ha,b,hb,hn⟩ := wedge_nonzero_pair hI hW (by omega) hf hs
        rw [extendedSpan_top_of_pair ha hb hn]
        have hr : projectionRank W=2 := by simp [projectionRank,hf,hs]
        rw [hr,min_eq_right (by omega)]
        simp [Module.finrank_prod]

theorem original_sum_rank_min {U V : Submodule F K} (hI : CrossInjective U V)
    (W : Submodule F (K × K)) (hW : W ≤ U.prod V) :
    IsLeast (sumRankValues W) (finrank K (extendedSpan W)) := by
  rw [extendedSpan_rank_formula hI W hW]
  exact sumRank_least W

end
end OPL144
