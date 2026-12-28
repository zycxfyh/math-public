/- UNCOMPILED. Exact incidence moments and a pointwise elementary short-line
   bound. This replaces the published Cauchy--Schwarz step by weaker but
   sufficient integer slack at the single verified prime candidate 100003. -/
import Height4ShiftCountingDraft
set_option autoImplicit false
open scoped BigOperators

namespace NCIHeight4.Counting
open NCIHeight4.Affine
noncomputable section
attribute [local instance] Classical.propDecidable
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def lineEquiv : AffineLine F ≃ (F ⊕ (F × F)) where
  toFun l := match l with
    | .vertical x => .inl x
    | .slope m b => .inr (m,b)
  invFun l := match l with
    | .inl x => .vertical x
    | .inr (m,b) => .slope m b
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l with | inl _ => rfl | inr q => cases q; rfl

theorem number_of_lines :
    Fintype.card (AffineLine F) = Fintype.card F*(Fintype.card F+1) := by
  rw [Fintype.card_congr (lineEquiv (F:=F)),Fintype.card_sum,Fintype.card_prod]
  ring

def inc (q : F × F) (l : AffineLine F) : Nat := if on l q then 1 else 0

theorem trace_as_filter (T : Finset (F × F)) (l : AffineLine F) :
    trace T l = T.filter (on l) := by
  ext q
  simp [trace,mem_points]

theorem trace_as_sum (T : Finset (F × F)) (l : AffineLine F) :
    (trace T l).card = ∑ q ∈ T, inc q l := by
  rw [trace_as_filter,Finset.card_filter]
  rfl

theorem point_inc_sum (q : F × F) : (∑ l, inc q l) = Fintype.card F+1 := by
  have h : (∑ l : AffineLine F, inc q l) = (throughPoint q).card := by
    rw [throughPoint,Finset.card_filter]
    rfl
  exact h.trans (point_degree q)

theorem first_moment (T : Finset (F × F)) :
    (∑ l, (trace T l).card) = T.card*(Fintype.card F+1) := by
  simp only [trace_as_sum]
  rw [Finset.sum_comm]
  simp [point_inc_sum]

def coin (q r : F × F) (l : AffineLine F) : Nat :=
  if on l q ∧ on l r then 1 else 0

theorem coincident_sum (T : Finset (F × F)) (l : AffineLine F) (q : F × F) :
    (∑ r ∈ T, coin q r l) = inc q l * (trace T l).card := by
  classical
  by_cases h : on l q
  · simp [coin,inc,h,trace_as_sum]
  · simp [coin,inc,h]

theorem trace_square (T : Finset (F × F)) (l : AffineLine F) :
    (trace T l).card*(trace T l).card =
      ∑ q ∈ T, ∑ r ∈ T, coin q r l := by
  simp only [coincident_sum]
  rw [← Finset.sum_mul, ← trace_as_sum]

theorem pair_inc_sum (q r : F × F) :
    (∑ l, coin q r l) = if q=r then Fintype.card F+1 else 1 := by
  classical
  by_cases h : q=r
  · subst r
    simpa [coin,inc] using point_inc_sum q
  · have hiff : ∀ l : AffineLine F, (on l q ∧ on l r) ↔ l=lineThrough q r := by
      intro l
      constructor
      · intro hl
        exact unique_through q r h l hl.1 hl.2
      · intro hl
        subst l
        exact ⟨through_left q r,through_right q r⟩
    simp [coin,h,hiff]

theorem point_pair_row (T : Finset (F × F)) (q : F × F) (hq : q ∈ T) :
    (∑ r ∈ T, if q=r then Fintype.card F+1 else 1) = T.card+Fintype.card F := by
  classical
  have h : ∀ r : F × F, (if q=r then Fintype.card F+1 else 1) =
      1 + (if q=r then Fintype.card F else 0) := by
    intro r
    split_ifs <;> omega
  simp_rw [h, Finset.sum_add_distrib]
  simp [hq]

theorem second_moment (T : Finset (F × F)) :
    (∑ l, (trace T l).card*(trace T l).card) =
      T.card*(T.card+Fintype.card F) := by
  simp only [trace_square]
  rw [Finset.sum_comm]
  calc
    _ = ∑ q ∈ T, (T.card+Fintype.card F) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_comm]
      simp_rw [pair_inc_sum]
      exact point_pair_row T q hq
    _ = _ := by simp

/-- Three exact cases. A short line contributes at most 47 points; a line
    of length >=48 satisfies j^2 >=48j. -/
theorem pointwise_short_bound (j : Nat) :
    48*j ≤ 48 + 2256*(if 2≤j ∧ j≤47 then 1 else 0) + j*j := by
  by_cases h : 2≤j ∧ j≤47
  · simp [h]
    omega
  · rw [if_neg h]
    by_cases small : j ≤ 1
    · omega
    · have large : 48 ≤ j := by omega
      have hmul := Nat.mul_le_mul_right j large
      omega

theorem many_short_lines_fixed (hf : Fintype.card F=100003)
    (T : Finset (F × F)) (lo : 2*100003 ≤ T.card) (hi : T.card ≤ 4*100003) :
    100*100003 ≤ (shortLines T).card := by
  classical
  have summed :
      (∑ l : AffineLine F, 48*(trace T l).card) ≤
      ∑ l : AffineLine F, (48 + 2256*(if 2≤(trace T l).card ∧
        (trace T l).card≤47 then 1 else 0) + (trace T l).card*(trace T l).card) :=
    Finset.sum_le_sum fun l _ => pointwise_short_bound (trace T l).card
  have hshort : (∑ l : AffineLine F,
      if 2≤(trace T l).card ∧ (trace T l).card≤47 then 1 else 0) =
      (shortLines T).card := by
    rw [shortLines, Finset.card_filter]
  have hl : (∑ _l : AffineLine F, 48) = 48*(100003*(100003+1)) := by
    rw [Finset.sum_const, Finset.card_univ, number_of_lines,hf]
    simp [mul_comm]
  have hS : 96*100003*(100003+1) ≤ 48*(∑ l : AffineLine F,(trace T l).card) := by
    rw [first_moment,hf]
    omega
  have hQ : (∑ l : AffineLine F,(trace T l).card*(trace T l).card) ≤
      (4*100003)*(5*100003) := by
    rw [second_moment,hf]
    exact Nat.mul_le_mul hi (by omega)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  rw [hl,hshort] at summed
  omega

/-- The concrete finite field and marking existence. No actual array of
    p^2 points or marking of p(p+1) lines is materialized by this argument. -/
abbrev PrimeField := ZMod 100003

local instance primeFact : Fact (Nat.Prime 100003) := ⟨fixedPrime⟩

theorem actual_marking_exists :
    ∃ base : Finset PrimeField, base.card=449 ∧
      ∃ m : AffineLine PrimeField → PrimeField,
        ∀ T : Finset (PrimeField × PrimeField),
          2*100003 ≤ T.card → T.card ≤ 4*100003 → ¬ Admissible base m T := by
  classical
  have hf : Fintype.card PrimeField=100003 := ZMod.card 100003
  have hsmall : 449 ≤ (Finset.univ : Finset PrimeField).card := by
    rw [Finset.card_univ,hf]; decide
  obtain ⟨base,_,hb⟩ := Finset.exists_subset_card_eq hsmall
  have hX : Fintype.card (PrimeField × PrimeField)=100003^2 := by simp [Fintype.card_prod,hf,pow_two]
  have hp : 1 ≤ Fintype.card (PrimeField × PrimeField) := by rw [hX]; norm_num
  have h1 : 4*100003+1 ≤ (2:Nat)^19 := by norm_num
  have h2 : Fintype.card (PrimeField × PrimeField) ≤ (2:Nat)^34 := by rw [hX]; norm_num
  have h3 : 19+34*(4*100003) < 2*(100*100003) := by norm_num
  obtain ⟨m,hm⟩ := good_marking_of_short_lines hf base hb (2*100003) (4*100003) (100*100003)
    (fewer_candidates_than_scale (2*100003) (4*100003) (100*100003) 19 34 hp h1 h2 h3)
    (many_short_lines_fixed hf)
  exact ⟨base,hb,m,hm⟩

end
end NCIHeight4.Counting
