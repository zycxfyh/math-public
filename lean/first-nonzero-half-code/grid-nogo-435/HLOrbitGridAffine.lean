import HLOrbitGridLift

/- Static affine helper candidate. UNCOMPILED. No path lifting, covering
   homotopy, simply-connectedness or additional topological dependency. -/
namespace HLHalf.GridAffine
open HLHalf.Round HLHalf.TupleLimit
open scoped BigOperators

def axes (n : ℕ) (u v : ℝ) : Vec (n+2) :=
  Fin.cases u (Fin.cases v (fun _ : Fin n => 0))

theorem l1_axes (n : ℕ) (u v s t : ℝ) :
    l1 (axes n u v) (axes n s t) = |u-s| + |v-t| := by
  simp [l1,axes,Fin.sum_univ_succ]

theorem axes_zero (n : ℕ) : axes n 0 0 = 0 := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp only [axes,Fin.cases_succ,Fin.cases_zero,Pi.zero_apply]
    · intro k; simp only [axes,Fin.cases_succ,Fin.cases_zero,Pi.zero_apply]

theorem axes_neg (n : ℕ) (u v : ℝ) : axes n (-u) (-v) = -axes n u v := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp only [axes,Fin.cases_succ,Fin.cases_zero,Pi.neg_apply]
    · intro k; simp only [axes,Fin.cases_succ,Pi.neg_apply,neg_zero]

-- A two-axis polygon from e0 to -e0, with every interior point at norm one.
noncomputable def axisPath (n m j : ℕ) : Vec (n+2) :=
  let t := (j : ℝ) / (m : ℝ)
  axes n (1-t) (1-|1-t|)

theorem axisPath_zero (n m : ℕ) : axisPath n m 0 = axes n 1 0 := by
  norm_num [axisPath]

theorem axisPath_end (n m : ℕ) (hm : 0 < m) :
    axisPath n m (2*m) = -axisPath n m 0 := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have ht : ((2*m:ℕ):ℝ)/(m:ℝ) = 2 := by
    push_cast
    exact mul_div_cancel_right₀ _ (ne_of_gt hm')
  rw [axisPath_zero]
  unfold axisPath
  rw [ht]
  norm_num
  simpa only [neg_zero] using axes_neg n 1 0

theorem axisPath_norm (n m j : ℕ) (hm : 0 < m) (hj : j ≤ 2*m) :
    l1 (axisPath n m j) 0 = 1 := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ (j:ℝ)/(m:ℝ) := by positivity
  have ht2 : (j:ℝ)/(m:ℝ) ≤ 2 := (div_le_iff₀ hm').mpr (by exact_mod_cast hj)
  have hab : |1-(j:ℝ)/(m:ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← axes_zero n]
  unfold axisPath
  rw [l1_axes]
  simp only [sub_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

theorem axisPath_step (n m j : ℕ) (hm : 0 < m) :
    l1 (axisPath n m j) (axisPath n m (j+1)) ≤ 2/(m:ℝ) := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have ht : ((j+1:ℕ):ℝ)/(m:ℝ) = (j:ℝ)/(m:ℝ)+1/(m:ℝ) := by
    rw [Nat.cast_succ,add_div]
  let a := 1-(j:ℝ)/(m:ℝ)
  let b := 1-((j+1:ℕ):ℝ)/(m:ℝ)
  have hdiff : a-b = 1/(m:ℝ) := by dsimp [a,b]; linarith
  have h1 : |a-b| = 1/(m:ℝ) := by rw [hdiff,abs_of_nonneg (by positivity)]
  have h2 : |(1-|a|)-(1-|b|)| ≤ 1/(m:ℝ) := by
    rw [show (1-|a|)-(1-|b|) = -(|a|-|b|) by ring,abs_neg,← h1]
    exact abs_abs_sub_abs_le_abs_sub a b
  change l1 (axes n a (1-|a|)) (axes n b (1-|b|)) ≤ _
  rw [l1_axes,h1]
  have he : (1:ℝ)/(m:ℝ) + 1/(m:ℝ) = 2/(m:ℝ) := by rw [← add_div]; norm_num
  exact (add_le_add (le_refl (1/(m:ℝ))) h2).trans (le_of_eq he)

theorem axisPath_end_ne (n m : ℕ) (hm : 0 < m) :
    axisPath n m (2*m) ≠ axisPath n m 0 := by
  rw [axisPath_end n m hm]
  intro h
  have hx : axisPath n m 0 = 0 := by
    funext i
    have hi := congrFun h i
    change -(axisPath n m 0 i) = axisPath n m 0 i at hi
    change axisPath n m 0 i = 0
    linarith
  have hnorm := axisPath_norm n m 0 hm (by omega)
  rw [hx,(l1_eq_zero_iff _ _).mpr rfl] at hnorm
  norm_num at hnorm

variable {n : ℕ}
def blend (t : ℝ) (u v : Vec n) : Vec n :=
  fun i => (1-t)*u i+t*v i

theorem blend_zero (u v : Vec n) : blend 0 u v = u := by funext i; simp [blend]
theorem blend_one (u v : Vec n) : blend 1 u v = v := by funext i; simp [blend]
theorem blend_same (u : Vec n) (t : ℝ) : blend t u u = u := by
  funext i
  dsimp [blend]
  ring

theorem blend_nonneg (u v : Vec n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) : ∀ i, 0 ≤ blend t u v i := by
  intro i
  unfold blend
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hu i)) (mul_nonneg ht0 (hv i))

theorem blend_norm (u v : Vec n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    l1 (blend t u v) 0 = (1-t)*l1 u 0+t*l1 v 0 := by
  unfold l1
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change |blend t u v i-0| = (1-t)*|u i-0|+t*|v i-0|
  simp only [sub_zero]
  rw [abs_of_nonneg (blend_nonneg u v t ht0 ht1 hu hv i),
      abs_of_nonneg (hu i),abs_of_nonneg (hv i)]
  rfl

theorem blend_horiz (u v z : Vec n) (t : ℝ) (ht : t ≤ 1) :
    l1 (blend t u z) (blend t v z) = (1-t)*l1 u v := by
  unfold l1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : blend t u z i-blend t v z i=(1-t)*(u i-v i) := by unfold blend; ring
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht)]

theorem blend_vert (u z : Vec n) (s t : ℝ) :
    l1 (blend s u z) (blend t u z) = |s-t| * l1 z u := by
  unfold l1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : blend s u z i-blend t u z i=(s-t)*(z i-u i) := by unfold blend; ring
  rw [he,abs_mul]

theorem self_neg_l1 (u : Vec n) : l1 u (-u) = 2*l1 u 0 := by
  unfold l1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change |u i-(-u i)| = 2*|u i-0|
  rw [show u i-(-u i)=2*u i by ring,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),sub_zero]

end HLHalf.GridAffine
