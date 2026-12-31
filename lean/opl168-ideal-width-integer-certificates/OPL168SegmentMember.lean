/- UNCOMPILED OPL168 geometric consumer: native closed-segment membership
in the rational plane, including degenerate endpoints.
Not yet all edge-edge intersection or a full tree-drawing specification. -/
import OPL168WidthTwo
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OPL168

def BetweenQ (a b c : ℚ) : Prop := (a ≤ c ∧ c ≤ b) ∨ (b ≤ c ∧ c ≤ a)

theorem between_affine {a b c t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : c = a+t*(b-a)) : BetweenQ a b c := by
  rcases le_total a b with hab|hba
  · left
    have h0 := mul_nonneg ht0 (sub_nonneg.mpr hab)
    have h1 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hab)
    constructor <;> nlinarith
  · right
    have h0 := mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr hba)
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (sub_nonpos.mpr hba)
    constructor <;> nlinarith

theorem affine_of_between {a b c : ℚ} (h : BetweenQ a b c) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ c = a+t*(b-a) := by
  rcases lt_trichotomy a b with hab|hab|hab
  · have hbounds : a ≤ c ∧ c ≤ b := by
      rcases h with h|h
      · exact h
      · exfalso; linarith [h.1,h.2]
    have hd : 0 < b-a := sub_pos.mpr hab
    let t := (c-a)/(b-a)
    have hm : t*(b-a)=c-a := div_mul_cancel₀ _ (ne_of_gt hd)
    refine ⟨t,div_nonneg (sub_nonneg.mpr hbounds.1) hd.le,?_,?_⟩
    · change (c-a)/(b-a) ≤ 1
      apply (div_le_iff₀ hd).mpr
      simpa using sub_le_sub_right hbounds.2 a
    · linarith
  · subst b
    have hc : c=a := by rcases h with h|h <;> linarith [h.1,h.2]
    exact ⟨0,le_rfl,zero_le_one,by simp [hc]⟩
  · have hbounds : b ≤ c ∧ c ≤ a := by
      rcases h with h|h
      · exfalso; linarith [h.1,h.2]
      · exact h
    have hd : 0 < a-b := sub_pos.mpr hab
    let t := (a-c)/(a-b)
    have hm : t*(a-b)=a-c := div_mul_cancel₀ _ (ne_of_gt hd)
    refine ⟨t,div_nonneg (sub_nonneg.mpr hbounds.2) hd.le,?_,?_⟩
    · change (a-c)/(a-b) ≤ 1
      apply (div_le_iff₀ hd).mpr
      simpa using sub_le_sub_left hbounds.1 a
    · nlinarith

-- The native Mathlib closed segment is the affine image of [0,1].
theorem segment_iff_box_orient (p q r : ℚ × ℚ) :
    r ∈ segment ℚ p q ↔ orient p q r = 0 ∧
      BetweenQ p.1 q.1 r.1 ∧ BetweenQ p.2 q.2 r.2 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t,ht,hr⟩
    have h1 := congrArg Prod.fst hr
    have h2 := congrArg Prod.snd hr
    change p.1+t*(q.1-p.1)=r.1 at h1
    change p.2+t*(q.2-p.2)=r.2 at h2
    refine ⟨?_,between_affine ht.1 ht.2 h1.symm,between_affine ht.1 ht.2 h2.symm⟩
    unfold orient
    rw [← h1,← h2]
    ring
  · rintro ⟨ho,hx,hy⟩
    by_cases hx0 : q.1-p.1 = 0
    · have hxp : q.1=p.1 := sub_eq_zero.mp hx0
      have hrx : r.1=p.1 := by
        rcases hx with h|h <;> linarith [h.1,h.2]
      obtain ⟨t,ht0,ht1,hr2⟩ := affine_of_between hy
      refine ⟨t,⟨ht0,ht1⟩,Prod.ext ?_ ?_⟩
      · change p.1+t*(q.1-p.1)=r.1
        rw [hx0,hrx,mul_zero,add_zero]
      · exact hr2.symm
    · obtain ⟨t,ht0,ht1,hr1⟩ := affine_of_between hx
      have hxr : r.1-p.1 = t*(q.1-p.1) := by rw [hr1]; ring
      unfold orient at ho
      rw [hxr] at ho
      have hp : (q.1-p.1)*(r.2-p.2-t*(q.2-p.2))=0 := by
        calc
          _ = (q.1-p.1)*(r.2-p.2) - (t*(q.1-p.1))*(q.2-p.2) := by ring
          _ = 0 := ho
      have hzero := (mul_eq_zero.mp hp).resolve_left hx0
      refine ⟨t,⟨ht0,ht1⟩,Prod.ext hr1.symm ?_⟩
      change p.2+t*(q.2-p.2)=r.2
      linarith

-- Pair difference sign data suffices for all uses of weak order.
theorem signEq_le {a b c d : ℚ} (h : SignEq (b-a) (d-c)) :
    (a ≤ b ↔ c ≤ d) ∧ (b ≤ a ↔ d ≤ c) := by
  constructor
  · have h0 : 0 ≤ b-a ↔ 0 ≤ d-c := by simpa only [not_lt] using not_congr h.1
    simpa only [sub_nonneg] using h0
  · have h0 : b-a ≤ 0 ↔ d-c ≤ 0 := by simpa only [not_lt] using not_congr h.2.2
    simpa only [sub_nonpos] using h0

theorem between_preserved {a b c a' b' c' : ℚ}
    (hac : SignEq (c-a) (c'-a')) (hbc : SignEq (c-b) (c'-b')) :
    BetweenQ a b c ↔ BetweenQ a' b' c' := by
  unfold BetweenQ
  rw [(signEq_le hac).1,(signEq_le hbc).2,(signEq_le hbc).1,(signEq_le hac).2]

-- Fixed horizontal coordinates. The previously proved sign certificates are
-- exactly the hypotheses needed by this native point-on-segment consumer.
theorem segment_membership_preserved (p q r : ℚ × ℚ) (a b c : ℚ)
    (hpr : SignEq (r.2-p.2) (c-a))
    (hqr : SignEq (r.2-q.2) (c-b))
    (ho : SignEq (orient p q r)
      (orient (p.1,a) (q.1,b) (r.1,c))) :
    r ∈ segment ℚ p q ↔ (r.1,c) ∈ segment ℚ (p.1,a) (q.1,b) := by
  rw [segment_iff_box_orient,segment_iff_box_orient]
  change (orient p q r = 0 ∧ BetweenQ p.1 q.1 r.1 ∧ BetweenQ p.2 q.2 r.2) ↔
    (orient (p.1,a) (q.1,b) (r.1,c)=0 ∧ BetweenQ p.1 q.1 r.1 ∧ BetweenQ a b c)
  rw [ho.2.1,between_preserved hpr hqr]

-- Reuse the accepted two-column compression as a native segment consumer.
theorem width_two_segment_compression {n : ℕ} (x y : Fin n → ℚ) (u v : ℚ)
    (hx : ∀ i, x i=u ∨ x i=v) :
    ∃ z : Fin n → ℕ, (∀ i, z i<n) ∧
      (∀ i j, SignEq (y j-y i) ((z j:ℚ)-(z i:ℚ))) ∧
      ∀ i j k, (x k,y k) ∈ segment ℚ (x i,y i) (x j,y j) ↔
        (x k,(z k:ℚ)) ∈ segment ℚ (x i,(z i:ℚ)) (x j,(z j:ℚ)) := by
  obtain ⟨z,hz,hpair,htri⟩ := width_two_rank_compression x y u v hx
  exact ⟨z,hz,hpair,fun i j k =>
    segment_membership_preserved (x i,y i) (x j,y j) (x k,y k)
      (z i) (z j) (z k) (hpair i k) (hpair j k) (htri i j k)⟩

end OPL168
