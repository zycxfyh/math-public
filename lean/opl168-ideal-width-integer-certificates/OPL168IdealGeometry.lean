/- UNCOMPILED next OPL168 geometric consumer. Native segments and exact sign
certificates; finite parent and ordered-child relations supplied, no NP claim. -/
import OPL168Parallel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OPL168

-- A common affine point with 0<t≤u≤1 forces the endpoint r into [p,q].
theorem shorter_endpoint_mem (p q r : ℚ × ℚ) {t u : ℚ}
    (ht : 0≤t) (hu : 0<u) (hle : t≤u)
    (he : p+t • (q-p) = p+u • (r-p)) :
    r ∈ segment ℚ p q := by
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  change p.1+t*(q.1-p.1) = p.1+u*(r.1-p.1) at ex
  change p.2+t*(q.2-p.2) = p.2+u*(r.2-p.2) at ey
  have hm : (t/u)*u=t := div_mul_cancel₀ _ (ne_of_gt hu)
  have hx : p.1+(t/u)*(q.1-p.1)=r.1 := by
    apply mul_right_cancel₀ (ne_of_gt hu)
    calc
      (p.1+(t/u)*(q.1-p.1))*u = p.1*u+((t/u)*u)*(q.1-p.1) := by ring
      _ = p.1*u+t*(q.1-p.1) := by rw [hm]
      _ = r.1*u := by linarith
  have hy : p.2+(t/u)*(q.2-p.2)=r.2 := by
    apply mul_right_cancel₀ (ne_of_gt hu)
    calc
      (p.2+(t/u)*(q.2-p.2))*u = p.2*u+((t/u)*u)*(q.2-p.2) := by ring
      _ = p.2*u+t*(q.2-p.2) := by rw [hm]
      _ = r.2*u := by linarith
  rw [segment_eq_image']
  exact ⟨t/u,⟨div_nonneg ht hu.le,(div_le_iff₀ hu).mpr (by simpa using hle)⟩,
    Prod.ext hx hy⟩

theorem incident_singleton_iff (p q r : ℚ × ℚ) (hq : q≠p) (hr : r≠p) :
    segment ℚ p q ∩ segment ℚ p r = {p} ↔
      q ∉ segment ℚ p r ∧ r ∉ segment ℚ p q := by
  constructor
  · intro h
    constructor
    · intro hmem
      apply hq
      have hm : q ∈ segment ℚ p q ∩ segment ℚ p r :=
        ⟨right_mem_segment ℚ p q,hmem⟩
      rw [h] at hm
      exact Set.mem_singleton_iff.mp hm
    · intro hmem
      apply hr
      have hm : r ∈ segment ℚ p q ∩ segment ℚ p r :=
        ⟨hmem,right_mem_segment ℚ p r⟩
      rw [h] at hm
      exact Set.mem_singleton_iff.mp hm
  · rintro ⟨hnq,hnr⟩
    ext w
    constructor
    · rintro ⟨hwq,hwr⟩
      apply Set.mem_singleton_iff.mpr
      by_contra hwp
      rw [segment_eq_image'] at hwq hwr
      obtain ⟨t,ht,het⟩ := hwq
      obtain ⟨u,hu,heu⟩ := hwr
      have htpos : 0<t := by
        by_contra hh
        have htzero : t=0 := le_antisymm (le_of_not_gt hh) ht.1
        apply hwp
        simpa [htzero] using het.symm
      have hupos : 0<u := by
        by_contra hh
        have huzero : u=0 := le_antisymm (le_of_not_gt hh) hu.1
        apply hwp
        simpa [huzero] using heu.symm
      rcases le_total t u with h|h
      · exact hnr (shorter_endpoint_mem p q r ht.1 hupos h (het.trans heu.symm))
      · exact hnq (shorter_endpoint_mem p r q hu.1 htpos h (heu.trans het.symm))
    · intro h
      have he := Set.mem_singleton_iff.mp h
      rw [he]
      exact ⟨left_mem_segment ℚ p q,left_mem_segment ℚ p r⟩

-- For a child below its parent, dx / downward rise is the horizontal
-- displacement per unit vertical fall. Positive denominators are essential.
def downSlope (p c : ℚ × ℚ) : ℚ := (c.1-p.1)/(p.2-c.2)

theorem child_order_iff_orient (p c d : ℚ × ℚ)
    (hc : c.2<p.2) (hd : d.2<p.2) :
    downSlope p c < downSlope p d ↔ 0 < orient p c d := by
  unfold downSlope
  rw [div_lt_div_iff₀ (sub_pos.mpr hc) (sub_pos.mpr hd)]
  unfold orient
  constructor <;> intro h <;> nlinarith

-- Parameters are the literal finite parent relation and the prescribed
-- strict left-to-right child pair relation. Tree/order axioms are external.
abbrev PosFun (n : ℕ) := Fin n → ℚ

def DrawPoint {n : ℕ} (x y : PosFun n) (i : Fin n) : ℚ × ℚ := (x i,y i)

def GeometricIdeal {n : ℕ} (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) (x y : PosFun n) : Prop :=
  Function.Injective (DrawPoint x y) ∧
  (∀ p c, parent p c → y c < y p) ∧
  (∀ p c d, before p c d → parent p c ∧ parent p d ∧
    downSlope (DrawPoint x y p) (DrawPoint x y c) <
      downSlope (DrawPoint x y p) (DrawPoint x y d)) ∧
  (∀ p c v, parent p c → v≠p → v≠c →
    DrawPoint x y v ∉ segment ℚ (DrawPoint x y p) (DrawPoint x y c)) ∧
  (∀ p c r s, parent p c → parent r s → p≠r → p≠s → c≠r → c≠s →
    ¬(segment ℚ (DrawPoint x y p) (DrawPoint x y c) ∩
      segment ℚ (DrawPoint x y r) (DrawPoint x y s)).Nonempty) ∧
  (∀ p q r, q≠r →
    (parent p q ∨ parent q p) → (parent p r ∨ parent r p) →
    segment ℚ (DrawPoint x y p) (DrawPoint x y q) ∩
      segment ℚ (DrawPoint x y p) (DrawPoint x y r) = {DrawPoint x y p})

theorem geometric_ideal_preserved {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (x y z : PosFun n)
    (hpair : ∀ i j, SignEq (y j-y i) (z j-z i))
    (htri : ∀ i j k, SignEq (orient (DrawPoint x y i) (DrawPoint x y j) (DrawPoint x y k))
      (orient (DrawPoint x z i) (DrawPoint x z j) (DrawPoint x z k)))
    (h : GeometricIdeal parent before x y) :
    GeometricIdeal parent before x z := by
  rcases h with ⟨hinj,hup,horder,hvertex,hdisj,hincident⟩
  have hinj' : Function.Injective (DrawPoint x z) := by
    intro i j he
    have hx : x i=x j := congrArg Prod.fst he
    have hz : z i=z j := congrArg Prod.snd he
    have hy : y j=y i := sub_eq_zero.mp ((hpair i j).2.1.mpr (sub_eq_zero.mpr hz.symm))
    exact hinj (Prod.ext hx hy.symm)
  have hup' : ∀ p c, parent p c → z c<z p := by
    intro p c hp
    exact sub_pos.mp ((hpair c p).2.2.mp (sub_pos.mpr (hup p c hp)))
  have hmem (i j k : Fin n) :
      DrawPoint x y k ∈ segment ℚ (DrawPoint x y i) (DrawPoint x y j) ↔
        DrawPoint x z k ∈ segment ℚ (DrawPoint x z i) (DrawPoint x z j) :=
    segment_membership_preserved (DrawPoint x y i) (DrawPoint x y j) (DrawPoint x y k)
      (z i) (z j) (z k) (hpair i k) (hpair j k) (htri i j k)
  refine ⟨hinj',hup',?_,?_,?_,?_⟩
  · intro p c d hb
    obtain ⟨hc,hd,ho⟩ := horder p c d hb
    have hs := (child_order_iff_orient (DrawPoint x y p) (DrawPoint x y c)
      (DrawPoint x y d) (hup p c hc) (hup p d hd)).mp ho
    exact ⟨hc,hd,(child_order_iff_orient (DrawPoint x z p) (DrawPoint x z c)
      (DrawPoint x z d) (hup' p c hc) (hup' p d hd)).mpr ((htri p c d).2.2.mp hs)⟩
  · intro p c v hp hvp hvc hm
    exact hvertex p c v hp hvp hvc ((hmem p c v).mpr hm)
  · intro p c r s hp hr hpr hps hcr hcs hm
    exact hdisj p c r s hp hr hpr hps hcr hcs
      ((closed_intersection_preserved (DrawPoint x y p) (DrawPoint x y c)
      (DrawPoint x y r) (DrawPoint x y s) (z p) (z c) (z r) (z s)
      (hpair p r) (hpair p s) (hpair c r) (hpair c s)
      (htri p c r) (htri p c s) (htri r s p) (htri r s c)).mpr hm)
  · intro p q r hqr hpq hpr
    have hqp : q≠p := by
      intro he
      subst q
      rcases hpq with h|h <;> exact (lt_irrefl _ (hup p p h))
    have hrp : r≠p := by
      intro he
      subst r
      rcases hpr with h|h <;> exact (lt_irrefl _ (hup p p h))
    have old := (incident_singleton_iff (DrawPoint x y p) (DrawPoint x y q)
      (DrawPoint x y r) (fun e => hqp (hinj e)) (fun e => hrp (hinj e))).mp
      (hincident p q r hqr hpq hpr)
    exact (incident_singleton_iff (DrawPoint x z p) (DrawPoint x z q)
      (DrawPoint x z r) (fun e => hqp (hinj' e)) (fun e => hrp (hinj' e))).mpr
      ⟨fun hm => old.1 ((hmem p r q).mpr hm),fun hm => old.2 ((hmem p q r).mpr hm)⟩

theorem geometric_ideal_iff {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (x y z : PosFun n)
    (hp : ∀ i j, SignEq (y j-y i) (z j-z i))
    (ht : ∀ i j k, SignEq (orient (DrawPoint x y i) (DrawPoint x y j) (DrawPoint x y k))
      (orient (DrawPoint x z i) (DrawPoint x z j) (DrawPoint x z k))) :
    GeometricIdeal parent before x y ↔ GeometricIdeal parent before x z := by
  constructor
  · exact geometric_ideal_preserved parent before x y z hp ht
  · apply geometric_ideal_preserved parent before x z y
    · intro i j
      exact ⟨(hp i j).1.symm,(hp i j).2.1.symm,(hp i j).2.2.symm⟩
    · intro i j k
      exact ⟨(ht i j k).1.symm,(ht i j k).2.1.symm,(ht i j k).2.2.symm⟩

-- Height ranks preserve every listed geometric predicate (not a width
-- computation algorithm; there must be at most two fixed x columns).
theorem width_two_geometric_ideal {n : ℕ}
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (x y : PosFun n) (u v : ℚ) (hx : ∀ i, x i=u ∨ x i=v)
    (h : GeometricIdeal parent before x y) :
    ∃ z : Fin n → ℕ, (∀ i,z i<n) ∧
      GeometricIdeal parent before x (fun i => (z i:ℚ)) := by
  obtain ⟨z,hz,hp,ht⟩ := width_two_rank_compression x y u v hx
  exact ⟨z,hz,geometric_ideal_preserved parent before x y (fun i => (z i:ℚ)) hp ht h⟩

end OPL168
