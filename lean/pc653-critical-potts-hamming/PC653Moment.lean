/- PC-653: finite one-step Hamming lower bound from a color-count observable.
Joint laws use all-observable marginal equalities, the exact finite-law semantics.
No restriction on whether the two chains choose the same update site. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace PC653
set_option autoImplicit false
open scoped BigOperators

abbrev Color := Fin 4
abbrev Config (S : Type*) := S → Color
def blue (a : Color) : ℝ := if a = 1 then 1 else 0

section FiniteSites
variable {S : Type*} [Fintype S] [DecidableEq S]

def update (x : Config S) (s : S) (a : Color) : Config S :=
  fun t => if t = s then a else x t

def hamming (x y : Config S) : ℝ :=
  ∑ t, if x t ≠ y t then (1:ℝ) else 0

def blueCount (x : Config S) : ℝ := ∑ t, blue (x t)

theorem blue_gap_le_hamming (x y : Config S) :
    blueCount y - blueCount x ≤ hamming x y := by
  unfold blueCount hamming
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t ht
  by_cases e : x t = y t
  · simp [e]
  · rw [if_pos e]
    by_cases hx : x t = 1 <;> by_cases hy : y t = 1 <;>
      norm_num [blue,hx,hy]

theorem blue_update (x : Config S) (s : S) (a : Color) :
    blueCount (update x s a) = blueCount x - blue (x s) + blue a := by
  unfold blueCount
  have hp : ∀ t : S,
      blue (update x s a t) =
        blue (x t) + (if t = s then blue a - blue (x s) else 0) := by
    intro t
    by_cases ht : t = s
    · subst t
      simp [update] <;> ring
    · simp [update,ht]
  simp_rw [hp]
  simp [Finset.sum_add_distrib] <;> ring

/-- Expectation for uniform site choice followed by the supplied site marginals.
At PC-653 these marginals are the exact critical heat-bath law. -/
def oneStepMoment (x : Config S) (p : S → Color → ℝ)
    (F : Config S → ℝ) : ℝ :=
  (∑ s, ∑ a, p s a * F (update x s a)) / (Fintype.card S : ℝ)

theorem blue_siteMoment (x : Config S) (p : S → Color → ℝ) (s : S)
    (hn : (∑ a, p s a) = 1) :
    (∑ a, p s a * blueCount (update x s a)) =
      blueCount x - blue (x s) + p s 1 := by
  calc
    _ = (∑ a, p s a) * (blueCount x - blue (x s)) +
        ∑ a, if a = (1:Color) then p s a else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [blue_update]
      by_cases h : a = 1 <;> simp [blue,h,mul_add]
    _ = _ := by simp [hn]

theorem blue_oneStepMoment (x : Config S) (p : S → Color → ℝ)
    (hn : ∀ s, (∑ a, p s a) = 1) :
    oneStepMoment x p blueCount =
      (((Fintype.card S : ℝ)-1)*blueCount x + ∑ s,p s 1) /
        (Fintype.card S : ℝ) := by
  unfold oneStepMoment
  simp_rw [blue_siteMoment x p _ (hn _)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [blueCount,sub_mul] <;> ring

/-- Joint law on output configurations; finite moment characterization avoids
imposing a common update-site choice on the joint law. -/
def jointMoment (J : Config S → Config S → ℝ)
    (F : Config S → Config S → ℝ) : ℝ := by
  classical
  exact ∑ u, ∑ v, J u v * F u v

structure OutputCoupling (x y : Config S) (p q : S → Color → ℝ)
    (J : Config S → Config S → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ J u v
  left : ∀ F : Config S → ℝ,
    jointMoment J (fun u _ => F u) = oneStepMoment x p F
  right : ∀ F : Config S → ℝ,
    jointMoment J (fun _ v => F v) = oneStepMoment y q F

theorem output_moment_lower (x y : Config S) (p q : S → Color → ℝ)
    (J : Config S → Config S → ℝ) (hJ : OutputCoupling x y p q J) :
    oneStepMoment y q blueCount - oneStepMoment x p blueCount ≤
      jointMoment J hamming := by
  classical
  calc
    _ = jointMoment J (fun u v => blueCount v - blueCount u) := by
      rw [← hJ.right blueCount, ← hJ.left blueCount]
      simp [jointMoment,mul_sub,Finset.sum_sub_distrib]
    _ ≤ _ := by
      unfold jointMoment
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul_of_nonneg_left (blue_gap_le_hamming u v) (hJ.nonneg u v)

/-- General exact drift bridge, with the actual finite-site marginal gap
provided by the torus-specific lemma. -/
theorem moment_obstruction (x y : Config S) (p q : S → Color → ℝ)
    (J : Config S → Config S → ℝ)
    (hJ : OutputCoupling x y p q J)
    (hp : ∀ s, (∑ a,p s a) = 1) (hq : ∀ s, (∑ a,q s a) = 1)
    (hc : 0 < Fintype.card S)
    (hB : blueCount y - blueCount x = 1)
    (hlocal : (∑ s : S, (q s 1 - p s 1)) = 63/40) :
    1 + (23/40:ℝ)/(Fintype.card S : ℝ) ≤ jointMoment J hamming := by
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have he : oneStepMoment y q blueCount - oneStepMoment x p blueCount =
      1 + (23/40:ℝ)/(Fintype.card S : ℝ) := by
    rw [blue_oneStepMoment y q hq,blue_oneStepMoment x p hp,← sub_div]
    have hs : ((∑ s,q s 1) - ∑ s,p s 1) = (63/40:ℝ) := by
      rw [Finset.sum_sub_distrib] at hlocal
      exact hlocal
    have hnum :
      ((Fintype.card S : ℝ)-1)*blueCount y + (∑ s,q s 1) -
        (((Fintype.card S : ℝ)-1)*blueCount x + ∑ s,p s 1) =
      (Fintype.card S : ℝ) + 23/40 := by
      calc
        _ = ((Fintype.card S : ℝ)-1)*(blueCount y-blueCount x) +
              ((∑ s,q s 1) - ∑ s,p s 1) := by ring
        _ = _ := by rw [hB,hs]; ring
    rw [hnum,add_div,div_self hn]
  rw [← he]
  exact output_moment_lower x y p q J hJ

#print axioms blue_gap_le_hamming
#print axioms blue_oneStepMoment
#print axioms output_moment_lower
#print axioms moment_obstruction
end FiniteSites
end PC653
