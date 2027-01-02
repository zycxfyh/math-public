import P062FeedbackDegree
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! P062 case 52a3a198e80ba892bee41422:
pure finite common-neighborhood continuation, no historical graph imports. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open scoped BigOperators
noncomputable section
universe u
variable {X : Type u} [DecidableEq X]

def common_step_goal : Prop :=
  ∀ (A : SimpleGraph X) (H P : Finset X) (D s : ℕ),
    H.Nonempty → P ⊆ H → P.card < s → s ≤ D →
    (∀ x ∈ H, D ≤ degreeOn A H x) →
    ∃ x ∈ H, x ∉ P ∧
      (D-s+1)*(common A H P).card ≤ H.card*(common A H (insert x P)).card

def common_power_goal : Prop :=
  ∀ (A : SimpleGraph X) (H : Finset X) (D s : ℕ),
    H.Nonempty → 0 < s → s ≤ D →
    (∀ x ∈ H, D ≤ degreeOn A H x) →
    ∃ P : Finset X, P ⊆ H ∧ P.card = s ∧
      (D-s+1)^s ≤ H.card^(s-1)*(common A H P).card

theorem common_subset (A : SimpleGraph X) (H P : Finset X) :
    common A H P ⊆ H := Finset.filter_subset _ _

theorem common_empty (A : SimpleGraph X) (H : Finset X) :
    common A H ∅ = H := by
  classical
  ext x
  simp [common]

theorem common_insert (A : SimpleGraph X) (H P : Finset X) (x : X) :
    common A H (insert x P) = (common A H P).filter (A.Adj x) := by
  classical
  ext y
  simp only [common, Finset.mem_filter]
  constructor
  · rintro ⟨hy,h⟩
    exact ⟨⟨hy,fun z hz => h z (Finset.mem_insert_of_mem hz)⟩,
      h x (Finset.mem_insert_self _ _)⟩
  · rintro ⟨⟨hy,h⟩,hxy⟩
    refine ⟨hy,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzP
    · exact hxy
    · exact h z hzP

theorem degreeOn_le_card_erase (A : SimpleGraph X) (H : Finset X) (v : X) :
    degreeOn A H v ≤ (H.erase v).card := by
  classical
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hyH,ha⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_erase.mpr ⟨(A.ne_of_adj ha).symm,hyH⟩

theorem degreeOn_sdiff_bound (A : SimpleGraph X) (H P : Finset X) (v : X) :
    degreeOn A H v ≤ degreeOn A (H \ P) v + P.card := by
  classical
  let E := H.filter (A.Adj v)
  have heq : E \ P = (H \ P).filter (A.Adj v) := by
    ext y
    simp only [E,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hH,ha⟩,hn⟩
      exact ⟨⟨hH,hn⟩,ha⟩
    · rintro ⟨⟨hH,hn⟩,ha⟩
      exact ⟨⟨hH,ha⟩,hn⟩
  have hl : E.card ≤ (E \ P).card + P.card := Finset.card_le_card_sdiff_add_card
  rw [heq] at hl
  exact hl

theorem degreeOn_sum_swap (A : SimpleGraph X) (C T : Finset X) :
    (∑ t ∈ T, degreeOn A C t) = ∑ x ∈ C, degreeOn A T x := by
  classical
  simp only [degreeOn_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : A.Adj t x
  · rw [if_pos h, if_pos h.symm]
  · have h' : ¬ A.Adj x t := fun hh => h hh.symm
    rw [if_neg h, if_neg h']

theorem common_step : common_step_goal (X := X) := by
  classical
  intro A H P D s hH hPH hPs hsD hdeg
  let C := H \ P
  let T := common A H P
  let b := D-s+1
  obtain ⟨v,hv⟩ := hH
  have hM : D < H.card := by
    have h := (hdeg v hv).trans (degreeOn_le_card_erase A H v)
    rw [Finset.card_erase_of_mem hv] at h
    have hp : 0 < H.card := Finset.card_pos.mpr ⟨v,hv⟩
    omega
  have hC : C.Nonempty := Finset.sdiff_nonempty_of_card_lt_card (show P.card < H.card by omega)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image C (degreeOn A T) hC
  have hbound (t : X) (ht : t ∈ T) : b ≤ degreeOn A C t := by
    have hTH : t ∈ H := common_subset A H P ht
    have h1 := hdeg t hTH
    have h2 := degreeOn_sdiff_bound A H P t
    change degreeOn A H t ≤ degreeOn A C t + P.card at h2
    dsimp [b]
    omega
  have hCS : C ⊆ H := Finset.sdiff_subset
  have hinc : b*T.card ≤ H.card*degreeOn A T x := by
    calc
      _ = ∑ _t ∈ T, b := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ T, degreeOn A C t := Finset.sum_le_sum hbound
      _ = ∑ z ∈ C, degreeOn A T z := degreeOn_sum_swap A C T
      _ ≤ ∑ _z ∈ C, degreeOn A T x := Finset.sum_le_sum hmax
      _ = C.card*degreeOn A T x := by simp
      _ ≤ H.card*degreeOn A T x := Nat.mul_le_mul_right _ (Finset.card_le_card hCS)
  refine ⟨x, hCS hx, (Finset.mem_sdiff.mp hx).2, ?_⟩
  rw [common_insert]
  exact hinc

theorem common_power : common_power_goal (X := X) := by
  classical
  intro A H D s hH hs hsD hdeg
  let b := D-s+1
  have hrec : ∀ j : ℕ, j ≤ s →
      ∃ P : Finset X, P ⊆ H ∧ P.card = j ∧
        b^j*H.card ≤ H.card^j*(common A H P).card := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      simp [common_empty]
    | succ j ih =>
      intro hj
      obtain ⟨P,hPH,hP,hI⟩ := ih (by omega)
      obtain ⟨x,hx,hxP,hstep⟩ :=
        common_step (X := X) A H P D s hH hPH (by omega) hsD hdeg
      change b*(common A H P).card ≤ H.card*(common A H (insert x P)).card at hstep
      refine ⟨insert x P,?_,by rw [Finset.card_insert_of_notMem hxP,hP],?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzP
        · exact hx
        · exact hPH hzP
      · calc
          b^(j+1)*H.card = b*(b^j*H.card) := by
            rw [pow_succ]; ac_rfl
          _ ≤ b*(H.card^j*(common A H P).card) := Nat.mul_le_mul_left _ hI
          _ = H.card^j*(b*(common A H P).card) := by ac_rfl
          _ ≤ H.card^j*(H.card*(common A H (insert x P)).card) :=
            Nat.mul_le_mul_left _ hstep
          _ = H.card^(j+1)*(common A H (insert x P)).card := by
            rw [pow_succ]; ac_rfl
  obtain ⟨P,hPH,hP,hI⟩ := hrec s le_rfl
  refine ⟨P,hPH,hP,?_⟩
  have hpow : H.card^s = H.card^(s-1)*H.card := by
    conv_lhs => rw [show s = s-1+1 by omega, pow_succ]
  rw [hpow] at hI
  have hI' : H.card*b^s ≤ H.card*(H.card^(s-1)*(common A H P).card) := by
    calc
      _ = b^s*H.card := Nat.mul_comm _ _
      _ ≤ _ := hI
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hI' (Finset.card_pos.mpr hH)

#print axioms common_subset
#print axioms common_empty
#print axioms common_insert
#print axioms degreeOn_le_card_erase
#print axioms degreeOn_sdiff_bound
#print axioms degreeOn_sum_swap
#print axioms common_step
#print axioms common_power
end
end WildRamseyIndependentFeedbackSpec
