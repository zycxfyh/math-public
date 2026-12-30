import P105CorrectionNet
import Mathlib.Topology.Order.MonotoneConvergence

/-! Candidate, uncompiled. The Archimedean unitization order and order-unit
gauge on E × ℝ, expressed explicitly to avoid replacing the native product order. -/
open Filter
open scoped Topology
namespace P105

variable {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [HasSolidNorm E] [IsOrderedAddMonoid E]

theorem norm_pos_bound (x : E) : ‖posPart x‖≤‖x‖ := by
  simpa [posPart_def] using norm_sup_le_add x 0

theorem norm_neg_bound (x : E) : ‖negPart x‖≤‖x‖ := by
  simpa [negPart_def] using norm_sup_le_add (-x) 0

theorem norm_parts (x : E) : ‖x‖≤‖posPart x‖+‖negPart x‖ := by
  simpa only [posPart_sub_negPart] using norm_sub_le (posPart x) (negPart x)

theorem norm_pos_subadd (x y : E) : ‖posPart (x+y)‖≤‖posPart x‖+‖posPart y‖ := by
  have h : posPart (x+y)≤posPart x+posPart y := by
    rw [posPart_def]
    exact sup_le (add_le_add (le_posPart x) (le_posPart y))
      (add_nonneg (posPart_nonneg x) (posPart_nonneg y))
  have hn : ‖posPart (x+y)‖≤‖posPart x+posPart y‖ := by
    apply norm_le_norm_of_abs_le_abs
    rwa [abs_of_nonneg (posPart_nonneg _),
      abs_of_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _))]
  exact hn.trans (norm_add_le _ _)

theorem norm_neg_subadd (x y : E) : ‖negPart (x+y)‖≤‖negPart x‖+‖negPart y‖ := by
  simpa [posPart_def,negPart_def,neg_add,add_comm (-x) (-y)] using norm_pos_subadd (-x) (-y)

def uLe (z w : E × ℝ) : Prop := ‖negPart (w.1-z.1)‖≤w.2-z.2

def gauge (z : E × ℝ) : ℝ := max (‖negPart z.1‖-z.2) (‖posPart z.1‖+z.2)

theorem uLe_refl (z : E × ℝ) : uLe z z := by simp [uLe]

theorem scalar_mono {z w : E × ℝ} (h : uLe z w) : z.2≤w.2 := by
  have hn := norm_nonneg (negPart (w.1-z.1))
  unfold uLe at h
  linarith

theorem uLe_trans {z w v : E × ℝ} (hzw : uLe z w) (hwv : uLe w v) :
    uLe z v := by
  unfold uLe at *
  have he : v.1-z.1=(v.1-w.1)+(w.1-z.1) := by abel
  rw [he]
  have h := norm_neg_subadd (v.1-w.1) (w.1-z.1)
  linarith

theorem uLe_antisymm {z w : E × ℝ} (hzw : uLe z w) (hwz : uLe w z) : z=w := by
  have ha : z.2=w.2 := le_antisymm (scalar_mono hzw) (scalar_mono hwz)
  unfold uLe at hzw hwz
  rw [ha,sub_self] at hzw hwz
  have h1 : negPart (w.1-z.1)=0 := norm_eq_zero.mp (le_antisymm hzw (norm_nonneg _))
  have h2 : negPart (z.1-w.1)=0 := norm_eq_zero.mp (le_antisymm hwz (norm_nonneg _))
  have hb1 : z.1≤w.1 := sub_nonneg.mp (negPart_eq_zero.mp h1)
  have hb2 : w.1≤z.1 := sub_nonneg.mp (negPart_eq_zero.mp h2)
  exact Prod.ext (le_antisymm hb1 hb2) ha

theorem neg_contravariant (z w : E × ℝ) : uLe (-z) (-w) ↔ uLe w z := by
  change ‖negPart (-w.1 - (-z.1))‖ ≤ -w.2 - (-z.2) ↔ ‖negPart (z.1-w.1)‖ ≤ z.2-w.2
  rw [show -w.1 - (-z.1) = z.1-w.1 by abel, show -w.2 - (-z.2) = z.2-w.2 by abel]

/-- Exactly the order interval between the two scalar multiples of (0,1). -/
theorem unit_interval_iff (z : E × ℝ) (t : ℝ) :
    uLe (0,-t) z ∧ uLe z (0,t) ↔ gauge z≤t := by
  unfold uLe gauge
  simp only [max_le_iff,sub_zero,zero_sub,
    negPart_def,posPart_def,neg_neg]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem gauge_bounds (z : E × ℝ) :
    |z.2|≤gauge z ∧ ‖z.1‖≤2*gauge z ∧ gauge z≤‖z.1‖+|z.2| := by
  have h1 : ‖negPart z.1‖-z.2≤gauge z := le_max_left _ _
  have h2 : ‖posPart z.1‖+z.2≤gauge z := le_max_right _ _
  have h3 := norm_nonneg (negPart z.1)
  have h4 := norm_nonneg (posPart z.1)
  have h5 := norm_parts z.1
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith,?_⟩
  · linarith
  · linarith
  · unfold gauge
    have hp := norm_pos_bound z.1
    have hn := norm_neg_bound z.1
    apply max_le
    · have h := neg_le_abs z.2; linarith
    · have h := le_abs_self z.2; linarith

theorem gauge_zero : gauge ((0 : E),(0 : ℝ))=0 := by simp [gauge]

theorem continuous_gauge : Continuous (gauge : E × ℝ → ℝ) := by
  unfold gauge
  exact (((continuous_negPart.comp continuous_fst).norm).sub continuous_snd).max
    (((continuous_posPart.comp continuous_fst).norm).add continuous_snd)

theorem closed_lower (q : E × ℝ) : IsClosed {z | uLe q z} := by
  unfold uLe
  exact isClosed_le ((continuous_negPart.comp (continuous_fst.sub continuous_const)).norm)
    (continuous_snd.sub continuous_const)

theorem closed_upper (q : E × ℝ) : IsClosed {z | uLe z q} := by
  unfold uLe
  exact isClosed_le ((continuous_negPart.comp (continuous_const.sub continuous_fst)).norm)
    (continuous_const.sub continuous_snd)

/-- Actual bounded intervals imply uniform bound of the first coordinates. -/
theorem first_bounded {ι : Type*} (z : ι → E × ℝ) (l u : E × ℝ)
    (h : ∀ i,uLe l (z i) ∧ uLe (z i) u) :
    ∃ B : ℝ,∀ i,‖(z i).1‖≤B := by
  refine ⟨u.2-l.2+‖u.1‖+‖l.1‖,?_⟩
  intro i
  obtain ⟨hl,hu⟩ := h i
  unfold uLe at hl hu
  have hp : ‖posPart (z i).1‖≤u.2-(z i).2+‖u.1‖ := by
    have hh := norm_pos_subadd ((z i).1-u.1) u.1
    rw [sub_add_cancel] at hh
    have he : posPart ((z i).1-u.1)=negPart (u.1-(z i).1) := by
      simp [posPart_def,negPart_def,neg_sub]
    rw [he] at hh
    have hn := norm_pos_bound u.1
    linarith
  have hn : ‖negPart (z i).1‖≤(z i).2-l.2+‖l.1‖ := by
    have hh := norm_neg_subadd ((z i).1-l.1) l.1
    rw [sub_add_cancel] at hh
    have hn' := norm_neg_bound l.1
    linarith
  have hpart := norm_parts (z i).1
  linarith

/-- The negative-part norm is precisely the distance from x to the
positive cone, with a genuine nearest point, not merely a bound. -/
theorem nearest_positive (x : E) :
    0 ≤ posPart x ∧ ‖x-posPart x‖=‖negPart x‖ ∧
      ∀ y : E,0≤y → ‖negPart x‖≤‖x-y‖ := by
  refine ⟨posPart_nonneg _, ?_,?_⟩
  · have he : x-posPart x= -negPart x := by
      nth_rw 1 [← posPart_sub_negPart x]
      abel
    rw [he,norm_neg]
  · intro y hy
    have h : negPart x≤negPart (x-y) := by
      simp only [negPart_def,neg_sub]
      have hx : -x≤y-x := by
        rw [sub_eq_add_neg _ x]
        exact le_add_of_nonneg_left hy
      exact sup_le_sup_right hx _
    have hn : ‖negPart x‖≤‖negPart (x-y)‖ := by
      apply norm_le_norm_of_abs_le_abs
      rwa [abs_of_nonneg (negPart_nonneg _),abs_of_nonneg (negPart_nonneg _)]
    exact hn.trans (norm_neg_bound _)

end P105
