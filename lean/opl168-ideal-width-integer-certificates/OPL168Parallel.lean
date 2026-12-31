/- UNCOMPILED: parallel and degenerate closed intersection, combined with actual
nonparallel theorem. Native rational Mathlib segments only. -/
import OPL168Nonparallel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OPL168

-- A closed interval overlap has an endpoint witness, including point intervals.
def OverlapQ (a b c d : ℚ) : Prop :=
  BetweenQ a b c ∨ BetweenQ a b d ∨ BetweenQ c d a ∨ BetweenQ c d b

theorem between_left (a b : ℚ) : BetweenQ a b a := by
  rcases le_total a b with h|h
  · exact Or.inl ⟨le_rfl,h⟩
  · exact Or.inr ⟨h,le_rfl⟩

theorem between_right (a b : ℚ) : BetweenQ a b b := by
  rcases le_total a b with h|h
  · exact Or.inl ⟨h,le_rfl⟩
  · exact Or.inr ⟨le_rfl,h⟩

theorem overlap_common {a b c d : ℚ} :
    OverlapQ a b c d ↔ ∃ t, BetweenQ a b t ∧ BetweenQ c d t := by
  constructor
  · intro h
    rcases h with h|h|h|h
    · exact ⟨c,h,between_left c d⟩
    · exact ⟨d,h,between_right c d⟩
    · exact ⟨a,between_left a b,h⟩
    · exact ⟨b,between_right a b,h⟩
  · rintro ⟨t,h1,h2⟩
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2
    · rcases le_total a c with h|h
      · exact Or.inl (Or.inl ⟨h,h2.1.trans h1.2⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h,h1.1.trans h2.2⟩)))
    · rcases le_total a d with h|h
      · exact Or.inr (Or.inl (Or.inl ⟨h,h2.1.trans h1.2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h,h1.1.trans h2.2⟩)))
    · rcases le_total b c with h|h
      · exact Or.inl (Or.inr ⟨h,h2.1.trans h1.2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,h1.1.trans h2.2⟩)))
    · rcases le_total b d with h|h
      · exact Or.inr (Or.inl (Or.inr ⟨h,h2.1.trans h1.2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,h1.1.trans h2.2⟩)))

theorem between_same {a c : ℚ} (h : BetweenQ a a c) : c=a := by
  rcases h with h|h <;> linarith [h.1,h.2]

theorem orient_affine (p q r s : ℚ × ℚ) (t : ℚ) :
    orient p q (r+t • (s-r)) =
      orient p q r+t*crossQ (q-p) (s-r) := by
  simp [orient,crossQ] <;> ring

theorem cross_swap (a b : ℚ × ℚ) : crossQ b a = -crossQ a b := by
  simp [crossQ] <;> ring

theorem orient_end_difference (p q r s : ℚ × ℚ) :
    orient p q s = orient p q r + crossQ (q-p) (s-r) := by
  simp [orient,crossQ] <;> ring

-- Nonpositive orientation products force both endpoint orientations zero
-- when directions are parallel, also valid if one segment is a point.
theorem parallel_orient_zero (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)=0)
    (h1 : orient p q r * orient p q s ≤ 0)
    (h2 : orient r s p * orient r s q ≤ 0) :
    orient p q r=0 ∧ orient p q s=0 ∧ orient r s p=0 ∧ orient r s q=0 := by
  have e1 := orient_end_difference p q r s
  rw [hD,add_zero] at e1
  have hD' : crossQ (s-r) (q-p)=0 := by rw [cross_swap,hD,neg_zero]
  have e2 := orient_end_difference r s p q
  rw [hD',add_zero] at e2
  rw [e1] at h1
  rw [e2] at h2
  have hz1 : orient p q r = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (not_lt_of_ge h1) (mul_pos_of_neg_of_neg h h)
    · exact (not_lt_of_ge h1) (mul_pos h h)
  have hz2 : orient r s p = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (not_lt_of_ge h2) (mul_pos_of_neg_of_neg h h)
    · exact (not_lt_of_ge h2) (mul_pos h h)
  exact ⟨hz1,e1.trans hz1,hz2,e2.trans hz2⟩

theorem line_same_x (p q a b : ℚ × ℚ) (hx : q.1-p.1≠0)
    (ha : orient p q a=0) (hb : orient p q b=0) (he : a.1=b.1) : a=b := by
  apply Prod.ext he
  unfold orient at ha hb
  rw [he] at ha
  have hp : (q.1-p.1)*(a.2-b.2)=0 := by
    calc
      _ = ((q.1-p.1)*(a.2-p.2)-(b.1-p.1)*(q.2-p.2)) -
          ((q.1-p.1)*(b.2-p.2)-(b.1-p.1)*(q.2-p.2)) := by ring
      _ = 0 := by rw [ha,hb]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hx)

theorem line_same_y (p q a b : ℚ × ℚ) (hy : q.2-p.2≠0)
    (ha : orient p q a=0) (hb : orient p q b=0) (he : a.2=b.2) : a=b := by
  refine Prod.ext ?_ he
  unfold orient at ha hb
  rw [he] at ha
  have hp : (a.1-b.1)*(q.2-p.2)=0 := by
    calc
      _ = ((q.1-p.1)*(b.2-p.2)-(b.1-p.1)*(q.2-p.2)) -
          ((q.1-p.1)*(b.2-p.2)-(a.1-p.1)*(q.2-p.2)) := by ring
      _ = 0 := by rw [ha,hb]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hy)

theorem affine_mem (p q : ℚ × ℚ) {t : ℚ} (h0 : 0≤t) (h1 : t≤1) :
    p+t • (q-p) ∈ segment ℚ p q := by
  rw [segment_eq_image']
  exact ⟨t,⟨h0,h1⟩,rfl⟩

-- Parallel sufficiency via one nonzero projection of the first line;
-- the second segment is allowed to be a point.
theorem parallel_closed_witness (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)=0)
    (hr : orient p q r=0) (hp : orient r s p=0)
    (hx : OverlapQ p.1 q.1 r.1 s.1) (hy : OverlapQ p.2 q.2 r.2 s.2) :
    (segment ℚ p q ∩ segment ℚ r s).Nonempty := by
  obtain ⟨X,hX1,hX2⟩ := overlap_common.mp hx
  obtain ⟨Y,hY1,hY2⟩ := overlap_common.mp hy
  by_cases hpx : q.1-p.1=0
  · by_cases hpy : q.2-p.2=0
    · have he : q=p := Prod.ext (sub_eq_zero.mp hpx) (sub_eq_zero.mp hpy)
      have hx' : X=p.1 := by rw [he] at hX1; exact between_same hX1
      have hy' : Y=p.2 := by rw [he] at hY1; exact between_same hY1
      have hm : p ∈ segment ℚ r s := (segment_iff_box_orient r s p).mpr
        ⟨hp,hx' ▸ hX2,hy' ▸ hY2⟩
      exact ⟨p,left_mem_segment ℚ p q,hm⟩
    · obtain ⟨t,ht0,ht1,ht⟩ := affine_of_between hY1
      obtain ⟨u,hu0,hu1,hu⟩ := affine_of_between hY2
      let a := p+t • (q-p)
      let b := r+u • (s-r)
      have ha : a ∈ segment ℚ p q := affine_mem p q ht0 ht1
      have hb : b ∈ segment ℚ r s := affine_mem r s hu0 hu1
      have hoa := ((segment_iff_box_orient p q a).mp ha).1
      have hob : orient p q b=0 := by
        change orient p q (r+u • (s-r))=0
        rw [orient_affine,hr,hD,mul_zero,add_zero]
      have he : a.2=b.2 := by
        change p.2+t*(q.2-p.2)=r.2+u*(s.2-r.2)
        rw [← ht,← hu]
      exact ⟨a,ha,(line_same_y p q a b hpy hoa hob he).symm ▸ hb⟩
  · obtain ⟨t,ht0,ht1,ht⟩ := affine_of_between hX1
    obtain ⟨u,hu0,hu1,hu⟩ := affine_of_between hX2
    let a := p+t • (q-p)
    let b := r+u • (s-r)
    have ha : a ∈ segment ℚ p q := affine_mem p q ht0 ht1
    have hb : b ∈ segment ℚ r s := affine_mem r s hu0 hu1
    have hoa := ((segment_iff_box_orient p q a).mp ha).1
    have hob : orient p q b=0 := by
      change orient p q (r+u • (s-r))=0
      rw [orient_affine,hr,hD,mul_zero,add_zero]
    have he : a.1=b.1 := by
      change p.1+t*(q.1-p.1)=r.1+u*(s.1-r.1)
      rw [← ht,← hu]
    exact ⟨a,ha,(line_same_x p q a b hpx hoa hob he).symm ▸ hb⟩

theorem parallel_closed_necessary (p q r s : ℚ × ℚ)
    (hD : crossQ (q-p) (s-r)=0)
    (h : (segment ℚ p q ∩ segment ℚ r s).Nonempty) :
    orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0 := by
  obtain ⟨a,ha,hb⟩ := h
  have hoa := ((segment_iff_box_orient p q a).mp ha).1
  have hob := ((segment_iff_box_orient r s a).mp hb).1
  rw [segment_eq_image'] at ha hb
  obtain ⟨t,_,ht⟩ := ha
  obtain ⟨u,_,hu⟩ := hb
  rw [← hu,orient_affine,hD,mul_zero,add_zero] at hoa
  have hD' : crossQ (s-r) (q-p)=0 := by rw [cross_swap,hD,neg_zero]
  rw [← ht,orient_affine,hD',mul_zero,add_zero] at hob
  simp [hoa,hob]

theorem closed_intersection_iff (p q r s : ℚ × ℚ) :
    (segment ℚ p q ∩ segment ℚ r s).Nonempty ↔
      (orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0) ∧
      OverlapQ p.1 q.1 r.1 s.1 ∧ OverlapQ p.2 q.2 r.2 s.2 := by
  constructor
  · intro h
    have hsign : orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0 := by
      by_cases hD : crossQ (q-p) (s-r)=0
      · exact parallel_closed_necessary p q r s hD h
      · exact (nonparallel_closed_intersection_iff p q r s hD).mp h
    obtain ⟨a,ha,hb⟩ := h
    obtain ⟨_,hx1,hy1⟩ := (segment_iff_box_orient p q a).mp ha
    obtain ⟨_,hx2,hy2⟩ := (segment_iff_box_orient r s a).mp hb
    exact ⟨hsign,overlap_common.mpr ⟨a.1,hx1,hx2⟩,
      overlap_common.mpr ⟨a.2,hy1,hy2⟩⟩
  · rintro ⟨⟨h1,h2⟩,hx,hy⟩
    by_cases hD : crossQ (q-p) (s-r)=0
    · obtain ⟨hr,_,hp,_⟩ := parallel_orient_zero p q r s hD h1 h2
      exact parallel_closed_witness p q r s hD hr hp hx hy
    · exact (nonparallel_closed_intersection_iff p q r s hD).mpr ⟨h1,h2⟩

theorem signEq_sub_reverse {a c a' c' : ℚ}
    (h : SignEq (c-a) (c'-a')) : SignEq (a-c) (a'-c') := by
  simpa only [neg_one_mul,neg_sub] using signEq_mul (-1) _ _ h

theorem overlap_preserved {a b c d a' b' c' d' : ℚ}
    (hac : SignEq (c-a) (c'-a')) (had : SignEq (d-a) (d'-a'))
    (hbc : SignEq (c-b) (c'-b')) (hbd : SignEq (d-b) (d'-b')) :
    OverlapQ a b c d ↔ OverlapQ a' b' c' d' := by
  unfold OverlapQ
  rw [between_preserved hac hbc,between_preserved had hbd,
    between_preserved (signEq_sub_reverse hac) (signEq_sub_reverse had),
    between_preserved (signEq_sub_reverse hbc) (signEq_sub_reverse hbd)]

theorem signEq_product_nonpos {a b c d : ℚ} (h1 : SignEq a b) (h2 : SignEq c d) :
    a*c≤0 ↔ b*d≤0 := by
  have he : a*c=0 ↔ b*d=0 := by
    rw [mul_eq_zero,mul_eq_zero,h1.2.1,h2.2.1]
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq,signEq_product_neg h1 h2,he]

theorem closed_intersection_preserved (p q r s : ℚ × ℚ) (a b c d : ℚ)
    (hpr : SignEq (r.2-p.2) (c-a)) (hps : SignEq (s.2-p.2) (d-a))
    (hqr : SignEq (r.2-q.2) (c-b)) (hqs : SignEq (s.2-q.2) (d-b))
    (h1 : SignEq (orient p q r) (orient (p.1,a) (q.1,b) (r.1,c)))
    (h2 : SignEq (orient p q s) (orient (p.1,a) (q.1,b) (s.1,d)))
    (h3 : SignEq (orient r s p) (orient (r.1,c) (s.1,d) (p.1,a)))
    (h4 : SignEq (orient r s q) (orient (r.1,c) (s.1,d) (q.1,b))) :
    (segment ℚ p q ∩ segment ℚ r s).Nonempty ↔
      (segment ℚ (p.1,a) (q.1,b) ∩ segment ℚ (r.1,c) (s.1,d)).Nonempty := by
  rw [closed_intersection_iff,closed_intersection_iff,
    signEq_product_nonpos h1 h2,signEq_product_nonpos h3 h4]
  change _ ∧ OverlapQ p.1 q.1 r.1 s.1 ∧ OverlapQ p.2 q.2 r.2 s.2 ↔
    _ ∧ OverlapQ p.1 q.1 r.1 s.1 ∧ OverlapQ a b c d
  rw [overlap_preserved hpr hps hqr hqs]

end OPL168
