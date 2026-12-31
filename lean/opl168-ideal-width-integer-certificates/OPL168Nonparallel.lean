/- UNCOMPILED: nonparallel rational closed intersection and proper crossing.
   Reuses native segment/openSegment, actual OPL168 orientation and sign APIs. -/
import OPL168SegmentMember
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OPL168

def crossQ (a b : ℚ × ℚ) : ℚ := a.1*b.2-a.2*b.1

def properCross (p q r s : ℚ × ℚ) : Prop :=
  crossQ (q-p) (s-r) ≠ 0 ∧
    (openSegment ℚ p q ∩ openSegment ℚ r s).Nonempty

-- Actual 2×2 affine Cramer identities, without a new linear solver.
theorem cross_params (a b c : ℚ × ℚ) (hD : crossQ a b ≠ 0) :
    let t := crossQ c b / crossQ a b
    let u := crossQ c a / crossQ a b
    t*a.1-u*b.1=c.1 ∧ t*a.2-u*b.2=c.2 := by
  dsimp only
  let D := crossQ a b
  let t := crossQ c b / D
  let u := crossQ c a / D
  have ht : t*D=crossQ c b := div_mul_cancel₀ _ hD
  have hu : u*D=crossQ c a := div_mul_cancel₀ _ hD
  change t*a.1-u*b.1=c.1 ∧ t*a.2-u*b.2=c.2
  constructor
  · apply mul_right_cancel₀ (show D≠0 from hD)
    calc
      _ = (t*D)*a.1-(u*D)*b.1 := by ring
      _ = _ := by rw [ht,hu]; simp [D,crossQ] <;> ring
  · apply mul_right_cancel₀ (show D≠0 from hD)
    calc
      _ = (t*D)*a.2-(u*D)*b.2 := by ring
      _ = _ := by rw [ht,hu]; simp [D,crossQ] <;> ring

theorem cross_unique (a b c : ℚ × ℚ) (hD : crossQ a b ≠ 0)
    {t u : ℚ} (h1 : t*a.1-u*b.1=c.1) (h2 : t*a.2-u*b.2=c.2) :
    t=crossQ c b/crossQ a b ∧ u=crossQ c a/crossQ a b := by
  have ht : t*crossQ a b=crossQ c b := by
    calc
      _ = (t*a.1-u*b.1)*b.2-(t*a.2-u*b.2)*b.1 := by simp [crossQ] <;> ring
      _ = _ := by rw [h1,h2]; rfl
  have hu : u*crossQ a b=crossQ c a := by
    calc
      _ = (t*a.1-u*b.1)*a.2-(t*a.2-u*b.2)*a.1 := by simp [crossQ] <;> ring
      _ = _ := by rw [h1,h2]; rfl
  constructor
  · apply mul_right_cancel₀ hD
    rw [ht,div_mul_cancel₀ _ hD]
  · apply mul_right_cancel₀ hD
    rw [hu,div_mul_cancel₀ _ hD]

theorem param_nonneg (D N : ℚ) (hD : D≠0) :
    -N*(D-N) ≤ 0 ↔ 0 ≤ N/D ∧ N/D ≤ 1 := by
  let t := N/D
  have ht : t*D=N := div_mul_cancel₀ _ hD
  have hd : 0 < D^2 := by
    rcases lt_or_gt_of_ne hD with h|h
    · simpa [pow_two] using mul_pos_of_neg_of_neg h h
    · simpa [pow_two] using mul_pos h h
  have he : -N*(D-N) = -(D^2)*(t*(1-t)) := by rw [← ht]; ring
  rw [he]
  change -(D^2)*(t*(1-t)) ≤ 0 ↔ 0 ≤ t ∧ t ≤ 1
  constructor
  · intro h
    have hp : 0 ≤ t*(1-t) := by
      by_contra hn
      have hp' := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hd) (lt_of_not_ge hn)
      linarith
    constructor
    · by_contra hn
      have ht0 := lt_of_not_ge hn
      have ht1 : 0 < 1-t := by linarith
      have := mul_neg_of_neg_of_pos ht0 ht1
      linarith
    · by_contra hn
      have ht1 := lt_of_not_ge hn
      have ht0 : 0 < t := by linarith
      have ht' : 1-t < 0 := by linarith
      have := mul_neg_of_pos_of_neg ht0 ht'
      linarith
  · rintro ⟨h0,h1⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (mul_nonneg h0 (sub_nonneg.mpr h1))

theorem param_pos (D N : ℚ) (hD : D≠0) :
    -N*(D-N) < 0 ↔ 0 < N/D ∧ N/D < 1 := by
  let t := N/D
  have ht : t*D=N := div_mul_cancel₀ _ hD
  have hd : 0 < D^2 := by
    rcases lt_or_gt_of_ne hD with h|h
    · simpa [pow_two] using mul_pos_of_neg_of_neg h h
    · simpa [pow_two] using mul_pos h h
  have he : -N*(D-N) = -(D^2)*(t*(1-t)) := by rw [← ht]; ring
  rw [he]
  change -(D^2)*(t*(1-t)) < 0 ↔ 0 < t ∧ t < 1
  constructor
  · intro h
    have hp : 0 < t*(1-t) := by
      by_contra hn
      have hp' := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le) (le_of_not_gt hn)
      linarith
    constructor
    · by_contra hn
      have ht0 := le_of_not_gt hn
      have ht1 : 0 ≤ 1-t := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg ht0 ht1
      linarith
    · by_contra hn
      have ht1 := le_of_not_gt hn
      have ht0 : 0 ≤ t := by linarith
      have ht' : 1-t ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos ht0 ht'
      linarith
  · rintro ⟨h0,h1⟩
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd)
      (mul_pos h0 (sub_pos.mpr h1))

theorem orient_cross_prod (p q r s : ℚ × ℚ) :
    orient p q r * orient p q s =
      -(crossQ (r-p) (q-p))*(crossQ (q-p) (s-r)-crossQ (r-p) (q-p)) ∧
    orient r s p * orient r s q =
      -(crossQ (r-p) (s-r))*(crossQ (q-p) (s-r)-crossQ (r-p) (s-r)) := by
  constructor <;> simp [orient,crossQ] <;> ring

theorem common_affine (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)≠0) :
    let t := crossQ (r-p) (s-r)/crossQ (q-p) (s-r)
    let u := crossQ (r-p) (q-p)/crossQ (q-p) (s-r)
    p+t • (q-p)=r+u • (s-r) := by
  dsimp only
  obtain ⟨h1,h2⟩ := cross_params (q-p) (s-r) (r-p) hD
  apply Prod.ext
  · change p.1+(crossQ (r-p) (s-r)/crossQ (q-p) (s-r))*(q.1-p.1) =
      r.1+(crossQ (r-p) (q-p)/crossQ (q-p) (s-r))*(s.1-r.1)
    change (crossQ (r-p) (s-r)/crossQ (q-p) (s-r))*(q.1-p.1) -
      (crossQ (r-p) (q-p)/crossQ (q-p) (s-r))*(s.1-r.1)=r.1-p.1 at h1
    linarith
  · change p.2+(crossQ (r-p) (s-r)/crossQ (q-p) (s-r))*(q.2-p.2) =
      r.2+(crossQ (r-p) (q-p)/crossQ (q-p) (s-r))*(s.2-r.2)
    change (crossQ (r-p) (s-r)/crossQ (q-p) (s-r))*(q.2-p.2) -
      (crossQ (r-p) (q-p)/crossQ (q-p) (s-r))*(s.2-r.2)=r.2-p.2 at h2
    linarith

theorem common_affine_unique (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)≠0) {t u : ℚ}
    (h : p+t • (q-p)=r+u • (s-r)) :
    t=crossQ (r-p) (s-r)/crossQ (q-p) (s-r) ∧
      u=crossQ (r-p) (q-p)/crossQ (q-p) (s-r) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change p.1+t*(q.1-p.1)=r.1+u*(s.1-r.1) at h1
  change p.2+t*(q.2-p.2)=r.2+u*(s.2-r.2) at h2
  apply cross_unique (q-p) (s-r) (r-p) hD
  · change t*(q.1-p.1)-u*(s.1-r.1)=r.1-p.1
    linarith
  · change t*(q.2-p.2)-u*(s.2-r.2)=r.2-p.2
    linarith

theorem nonparallel_closed_intersection_iff (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)≠0) :
    (segment ℚ p q ∩ segment ℚ r s).Nonempty ↔
    orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0 := by
  rw [(orient_cross_prod p q r s).1,(orient_cross_prod p q r s).2,
    param_nonneg _ _ hD,param_nonneg _ _ hD]
  rw [segment_eq_image',segment_eq_image']
  constructor
  · rintro ⟨v,⟨⟨t,ht,he1⟩,⟨u,hu,he2⟩⟩⟩
    obtain ⟨h1,h2⟩ := common_affine_unique p q r s hD (he1.trans he2.symm)
    exact ⟨h2 ▸ hu,h1 ▸ ht⟩
  · rintro ⟨hu,ht⟩
    refine ⟨p+(crossQ (r-p) (s-r)/crossQ (q-p) (s-r)) • (q-p),
      ⟨⟨_,ht,rfl⟩,⟨_,hu,?_⟩⟩⟩
    exact (common_affine p q r s hD).symm

theorem nonparallel_open_intersection_iff (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)≠0) :
    (openSegment ℚ p q ∩ openSegment ℚ r s).Nonempty ↔
    orient p q r * orient p q s < 0 ∧ orient r s p * orient r s q < 0 := by
  rw [(orient_cross_prod p q r s).1,(orient_cross_prod p q r s).2,
    param_pos _ _ hD,param_pos _ _ hD]
  rw [openSegment_eq_image',openSegment_eq_image']
  constructor
  · rintro ⟨v,⟨⟨t,ht,he1⟩,⟨u,hu,he2⟩⟩⟩
    obtain ⟨h1,h2⟩ := common_affine_unique p q r s hD (he1.trans he2.symm)
    exact ⟨h2 ▸ hu,h1 ▸ ht⟩
  · rintro ⟨hu,ht⟩
    refine ⟨p+(crossQ (r-p) (s-r)/crossQ (q-p) (s-r)) • (q-p),
      ⟨⟨_,ht,rfl⟩,⟨_,hu,?_⟩⟩⟩
    exact (common_affine p q r s hD).symm

theorem proper_crossing_iff (p q r s : ℚ × ℚ) :
    properCross p q r s ↔
    orient p q r * orient p q s < 0 ∧ orient r s p * orient r s q < 0 := by
  constructor
  · rintro ⟨hD,h⟩
    exact (nonparallel_open_intersection_iff p q r s hD).mp h
  · intro h
    have hD : crossQ (q-p) (s-r)≠0 := by
      intro hz
      have he := h.1
      rw [(orient_cross_prod p q r s).1,hz,zero_sub] at he
      have hp : 0 ≤ -(crossQ (r-p) (q-p)) * -(crossQ (r-p) (q-p)) :=
        mul_self_nonneg _
      linarith
    exact ⟨hD,(nonparallel_open_intersection_iff p q r s hD).mpr h⟩

theorem signEq_product_neg {a b c d : ℚ} (h1 : SignEq a b) (h2 : SignEq c d) :
    a*c<0 ↔ b*d<0 := by
  calc
    a*c<0 ↔ c*a<0 := by rw [mul_comm a c]
    _ ↔ c*b<0 := (signEq_mul c a b h1).1
    _ ↔ b*c<0 := by rw [mul_comm c b]
    _ ↔ b*d<0 := (signEq_mul b c d h2).1

-- All four triple orientation signs determine proper crossing, even when
-- nonparallelism itself is not separately supplied for the two drawings.
theorem proper_crossing_preserved (p q r s p' q' r' s' : ℚ × ℚ)
    (h1 : SignEq (orient p q r) (orient p' q' r'))
    (h2 : SignEq (orient p q s) (orient p' q' s'))
    (h3 : SignEq (orient r s p) (orient r' s' p'))
    (h4 : SignEq (orient r s q) (orient r' s' q')) :
    properCross p q r s ↔ properCross p' q' r' s' := by
  rw [proper_crossing_iff,proper_crossing_iff,
    signEq_product_neg h1 h2,signEq_product_neg h3 h4]

end OPL168
