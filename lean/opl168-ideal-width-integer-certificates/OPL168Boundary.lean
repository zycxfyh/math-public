/- UNCOMPILED OPL168: finite rational boundary step, no LP solver. -/
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OPL168
open Finset

-- Slack is nonnegative; an active row has slack zero.
-- We know a direction preserving active rows and decreasing some row.
theorem first_boundary {J : Type*} [DecidableEq J]
    (rows : Finset J) (slack drift : J → ℚ)
    (hfeas : ∀ j ∈ rows, 0 ≤ slack j)
    (hactive : ∀ j ∈ rows, slack j = 0 → drift j = 0)
    (hneg : ∃ j ∈ rows, drift j < 0) :
    ∃ t : ℚ, 0 < t ∧
      (∀ j ∈ rows, 0 ≤ slack j + t * drift j) ∧
      (∀ j ∈ rows, slack j = 0 → slack j + t * drift j = 0) ∧
      (∃ j ∈ rows, 0 < slack j ∧ drift j < 0 ∧ slack j + t * drift j = 0) := by
  let D := rows.filter fun j => drift j < 0
  have hD : D.Nonempty := by
    obtain ⟨j,hj,hd⟩ := hneg
    exact ⟨j,mem_filter.mpr ⟨hj,hd⟩⟩
  let ratio := fun j => slack j / (-drift j)
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image D ratio hD
  have hk' := mem_filter.mp hk
  have hspos (j) (hj : j ∈ D) : 0 < slack j := by
    have h := mem_filter.mp hj
    by_contra hn
    have he : slack j = 0 := le_antisymm (le_of_not_gt hn) (hfeas j h.1)
    exact (ne_of_lt h.2) (hactive j h.1 he)
  have ht : 0 < ratio k := div_pos (hspos k hk) (neg_pos.mpr hk'.2)
  refine ⟨ratio k,ht,?_,?_,k,hk'.1,hspos k hk,hk'.2,?_⟩
  · intro j hj
    by_cases hd : drift j < 0
    · have hjD : j ∈ D := mem_filter.mpr ⟨hj,hd⟩
      have hle : ratio k ≤ slack j / (-drift j) := hmin j hjD
      have hp := (le_div_iff₀ (neg_pos.mpr hd)).mp hle
      rw [mul_neg] at hp
      linarith
    · exact add_nonneg (hfeas j hj) (mul_nonneg ht.le (le_of_not_gt hd))
  · intro j hj he
    simp [he,hactive j hj he]
  · have hmul : ratio k * (-drift k) = slack k :=
      div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hk'.2))
    rw [mul_neg] at hmul
    linarith

-- Literal finite family of rational linear inequalities, active set as a Finset.
variable {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}

def FeasibleRows (R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ) (b : J → ℚ)
    (y : Fin n → ℚ) : Prop := ∀ j, b j ≤ R j y

noncomputable def activeRows (R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ)
    (b : J → ℚ) (y : Fin n → ℚ) : Finset J :=
  Finset.univ.filter fun j => R j y = b j

theorem boundary_linear {R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ} {b : J → ℚ}
    {y d : Fin n → ℚ} (hy : FeasibleRows R b y)
    (ha : ∀ j ∈ activeRows R b y, R j d = 0)
    (hneg : ∃ j, R j d < 0) :
    ∃ t : ℚ, 0 < t ∧ FeasibleRows R b (y+t • d) ∧
      activeRows R b y ⊆ activeRows R b (y+t • d) ∧
      ∃ j, j ∉ activeRows R b y ∧ j ∈ activeRows R b (y+t • d) ∧ R j d < 0 := by
  obtain ⟨t,ht,hf,hpres,j,hj,hsl,hdr,hnew⟩ :=
    first_boundary Finset.univ (fun j => R j y - b j) (fun j => R j d)
      (fun j _ => sub_nonneg.mpr (hy j))
      (fun j _ he => ha j (mem_filter.mpr ⟨mem_univ j,sub_eq_zero.mp he⟩))
      (by obtain ⟨j,hj⟩ := hneg; exact ⟨j,mem_univ j,hj⟩)
  have hadd (k : J) : R k (y+t • d) = R k y + t * R k d := by
    rw [map_add,map_smul] <;> rfl
  refine ⟨t,ht,?_,?_,j,?_,?_,hdr⟩
  · intro k
    have h := hf k (mem_univ k)
    rw [hadd]
    linarith
  · intro k hk
    have he : R k y = b k := (mem_filter.mp hk).2
    apply mem_filter.mpr
    refine ⟨mem_univ k,?_⟩
    rw [hadd,he,ha k hk,mul_zero,add_zero]
  · intro hjold
    have he := (mem_filter.mp hjold).2
    linarith
  · apply mem_filter.mpr
    refine ⟨mem_univ j,?_⟩
    rw [hadd]
    linarith

-- The coordinate nonnegativity inequalities are present literally as rows.
def HasCoordinateRows (R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ) (b : J → ℚ) : Prop :=
  ∀ i, ∃ j, b j = 0 ∧ ∀ x, R j x = x i

theorem boundary_nonzero {R : J → (Fin n → ℚ) →ₗ[ℚ] ℚ} {b : J → ℚ}
    {y d : Fin n → ℚ} (hy : FeasibleRows R b y)
    (hc : HasCoordinateRows R b)
    (ha : ∀ j ∈ activeRows R b y, R j d = 0) (hd : d ≠ 0) :
    ∃ e : Fin n → ℚ, (e = d ∨ e = -d) ∧
      ∃ t : ℚ, 0 < t ∧ FeasibleRows R b (y+t • e) ∧
        activeRows R b y ⊆ activeRows R b (y+t • e) ∧
        ∃ j, j ∉ activeRows R b y ∧ j ∈ activeRows R b (y+t • e) ∧
          R j e < 0 := by
  have hi : ∃ i, d i ≠ 0 := by
    by_contra hn
    apply hd
    funext i
    by_contra h
    exact hn ⟨i,h⟩
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hbj,hj⟩ := hc i
  by_cases hn : d i < 0
  · exact ⟨d,Or.inl rfl,boundary_linear hy ha ⟨j,by rw [hj]; exact hn⟩⟩
  · have hp : 0 < d i := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hi)
    have hneg : ∃ j, R j (-d) < 0 := ⟨j,by rw [hj]; simpa using (neg_lt_zero.mpr hp : -d i < 0)⟩
    have ha' : ∀ j ∈ activeRows R b y, R j (-d) = 0 := by
      intro k hk
      rw [map_neg,ha k hk,neg_zero]
    exact ⟨-d,Or.inr rfl,boundary_linear hy ha' hneg⟩

end OPL168
