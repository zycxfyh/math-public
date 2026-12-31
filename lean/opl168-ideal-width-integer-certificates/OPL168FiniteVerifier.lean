/- UNCOMPILED OPL168 finite verifier using actual native geometric equivalences.
Tree and child-order relations supplied; no complexity claim. -/
import OPL168BoundedGeometry

namespace OPL168

def PointOnQ (p q r : ℚ × ℚ) : Prop :=
  orient p q r=0 ∧ BetweenQ p.1 q.1 r.1 ∧ BetweenQ p.2 q.2 r.2

def ClosedMeetsQ (p q r s : ℚ × ℚ) : Prop :=
  (orient p q r * orient p q s ≤ 0 ∧ orient r s p * orient r s q ≤ 0) ∧
      OverlapQ p.1 q.1 r.1 s.1 ∧ OverlapQ p.2 q.2 r.2 s.2

-- Predicate contains only finite comparisons of rational numbers,
-- including the correct endpoint tests for incident edges.
def IdealDiscrete {n : ℕ} (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) (x y : PosFun n) : Prop :=
  (∀ i j, DrawPoint x y i = DrawPoint x y j → i=j) ∧
  (∀ p c, parent p c → y c<y p) ∧
  (∀ p c d, before p c d → parent p c ∧ parent p d ∧
    0 < orient (DrawPoint x y p) (DrawPoint x y c) (DrawPoint x y d)) ∧
  (∀ p c v, parent p c → v≠p → v≠c →
    ¬PointOnQ (DrawPoint x y p) (DrawPoint x y c) (DrawPoint x y v)) ∧
  (∀ p c r s, parent p c → parent r s → p≠r → p≠s → c≠r → c≠s →
    ¬ClosedMeetsQ (DrawPoint x y p) (DrawPoint x y c)
      (DrawPoint x y r) (DrawPoint x y s)) ∧
  (∀ p q r, q≠r →
    (parent p q ∨ parent q p) → (parent p r ∨ parent r p) →
    ¬PointOnQ (DrawPoint x y p) (DrawPoint x y r) (DrawPoint x y q) ∧
    ¬PointOnQ (DrawPoint x y p) (DrawPoint x y q) (DrawPoint x y r))

theorem pointOnQ_iff (p q r : ℚ × ℚ) :
    PointOnQ p q r ↔ r ∈ segment ℚ p q :=
  (segment_iff_box_orient p q r).symm

theorem closedMeetsQ_iff (p q r s : ℚ × ℚ) :
    ClosedMeetsQ p q r s ↔ (segment ℚ p q ∩ segment ℚ r s).Nonempty :=
  (closed_intersection_iff p q r s).symm

theorem incident_indices_ne {n : ℕ} (parent : Fin n → Fin n → Prop) (y : PosFun n)
    (hup : ∀ p c, parent p c → y c<y p) (p q : Fin n)
    (h : parent p q ∨ parent q p) : q≠p := by
  intro e
  subst q
  rcases h with h|h <;> exact (lt_irrefl _ (hup p p h))

theorem ideal_discrete_iff {n : ℕ} (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) (x y : PosFun n) :
    IdealDiscrete parent before x y ↔ GeometricIdeal parent before x y := by
  constructor
  · rintro ⟨hinj,hup,hord,hvert,hdisj,hinc⟩
    refine ⟨fun {i j} => hinj i j,hup,?_,?_,?_,?_⟩
    · intro p c d hb
      obtain ⟨hc,hd,h⟩ := hord p c d hb
      exact ⟨hc,hd,(child_order_iff_orient (DrawPoint x y p) (DrawPoint x y c)
        (DrawPoint x y d) (hup p c hc) (hup p d hd)).mpr h⟩
    · intro p c v hp hvp hvc hm
      exact hvert p c v hp hvp hvc ((pointOnQ_iff _ _ _).mpr hm)
    · intro p c r s hp hr hpr hps hcr hcs hm
      exact hdisj p c r s hp hr hpr hps hcr hcs ((closedMeetsQ_iff _ _ _ _).mpr hm)
    · intro p q r hqr hpq hpr
      have hqp := incident_indices_ne parent y hup p q hpq
      have hrp := incident_indices_ne parent y hup p r hpr
      obtain ⟨hq,hr⟩ := hinc p q r hqr hpq hpr
      exact (incident_singleton_iff _ _ _
        (fun e => hqp (hinj q p e)) (fun e => hrp (hinj r p e))).mpr
        ⟨fun hm => hq ((pointOnQ_iff _ _ _).mpr hm),
          fun hm => hr ((pointOnQ_iff _ _ _).mpr hm)⟩
  · rintro ⟨hinj,hup,hord,hvert,hdisj,hinc⟩
    refine ⟨fun i j e => hinj e,hup,?_,?_,?_,?_⟩
    · intro p c d hb
      obtain ⟨hc,hd,h⟩ := hord p c d hb
      exact ⟨hc,hd,(child_order_iff_orient (DrawPoint x y p) (DrawPoint x y c)
        (DrawPoint x y d) (hup p c hc) (hup p d hd)).mp h⟩
    · intro p c v hp hvp hvc hm
      exact hvert p c v hp hvp hvc ((pointOnQ_iff _ _ _).mp hm)
    · intro p c r s hp hr hpr hps hcr hcs hm
      exact hdisj p c r s hp hr hpr hps hcr hcs ((closedMeetsQ_iff _ _ _ _).mp hm)
    · intro p q r hqr hpq hpr
      have hqp := incident_indices_ne parent y hup p q hpq
      have hrp := incident_indices_ne parent y hup p r hpr
      obtain ⟨hq,hr⟩ := (incident_singleton_iff _ _ _
        (fun e => hqp (hinj e)) (fun e => hrp (hinj e))).mp (hinc p q r hqr hpq hpr)
      exact ⟨fun hm => hq ((pointOnQ_iff _ _ _).mp hm),
        fun hm => hr ((pointOnQ_iff _ _ _).mp hm)⟩

-- Instances explicitly unfold each finite arithmetic test, with no
-- classical proposition oracle and no unrestricted quantification.
instance (p q r : ℚ × ℚ) : Decidable (PointOnQ p q r) := by
  unfold PointOnQ BetweenQ
  infer_instance

instance (p q r s : ℚ × ℚ) : Decidable (ClosedMeetsQ p q r s) := by
  unfold ClosedMeetsQ OverlapQ BetweenQ
  infer_instance

-- Construct finite dependent deciders explicitly; this avoids the nested
-- typeclass search depth of the six large conjunctions.
def decAllFin {n : ℕ} (P : Fin n → Prop) (d : ∀ i, Decidable (P i)) :
    Decidable (∀ i,P i) := by
  letI : DecidablePred P := d
  infer_instance

instance {n : ℕ} (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) [DecidableRel parent]
    [∀ p c d, Decidable (before p c d)] (x y : PosFun n) :
    Decidable (IdealDiscrete parent before x y) := by
  letI d1 : Decidable (∀ i j, DrawPoint x y i = DrawPoint x y j → i=j) :=
    decAllFin _ (fun i => decAllFin _ (fun j => inferInstance))
  letI d2 : Decidable (∀ p c, parent p c → y c<y p) :=
    decAllFin _ (fun p => decAllFin _ (fun c => inferInstance))
  letI d3 : Decidable (∀ p c d, before p c d → parent p c ∧ parent p d ∧
      0 < orient (DrawPoint x y p) (DrawPoint x y c) (DrawPoint x y d)) :=
    decAllFin _ (fun p => decAllFin _ (fun c => decAllFin _ (fun d => inferInstance)))
  letI d4 : Decidable (∀ p c v, parent p c → v≠p → v≠c →
      ¬PointOnQ (DrawPoint x y p) (DrawPoint x y c) (DrawPoint x y v)) :=
    decAllFin _ (fun p => decAllFin _ (fun c => decAllFin _ (fun v => inferInstance)))
  letI d5 : Decidable (∀ p c r s, parent p c → parent r s → p≠r → p≠s → c≠r → c≠s →
      ¬ClosedMeetsQ (DrawPoint x y p) (DrawPoint x y c)
        (DrawPoint x y r) (DrawPoint x y s)) :=
    decAllFin _ (fun p => decAllFin _ (fun c => decAllFin _ (fun r =>
      decAllFin _ (fun s => inferInstance))))
  letI d6 : Decidable (∀ p q r, q≠r →
      (parent p q ∨ parent q p) → (parent p r ∨ parent r p) →
      ¬PointOnQ (DrawPoint x y p) (DrawPoint x y r) (DrawPoint x y q) ∧
      ¬PointOnQ (DrawPoint x y p) (DrawPoint x y q) (DrawPoint x y r)) :=
    decAllFin _ (fun p => decAllFin _ (fun q => decAllFin _ (fun r => inferInstance)))
  unfold IdealDiscrete
  infer_instance

def HeightBound (n W : ℕ) : ℕ := n.factorial * max 1 (W-1)^(n-1)

theorem heightBound_cast (n W : ℕ) (hW : 0<W) :
    (HeightBound n W:ℤ) = (n.factorial:ℤ)*max 1 ((W:ℤ)-1)^(n-1) := by
  unfold HeightBound
  have h : 1≤W := hW
  simp [Int.natCast_sub h]

-- Supply integer grid columns by Fin W; theorem preserves those exact columns.
theorem fixed_columns_bounded_iff {n W : ℕ} (hW : 0<W)
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    (x : Fin n → Fin W) :
    (∃ y : PosFun n, GeometricIdeal parent before (fun i => (x i).val) y) ↔
    (∃ z : Fin n → Fin (HeightBound n W + 1),
      IdealDiscrete parent before (fun i => (x i).val) (fun i => (z i).val)) := by
  constructor
  · rintro ⟨y,hy⟩
    have hx (i : Fin n) : (0:ℤ)≤((x i).val:ℤ) ∧ ((x i).val:ℤ)<(W:ℤ) := by
      exact ⟨by omega,by exact_mod_cast (x i).isLt⟩
    have hwi : (1:ℤ)≤(W:ℤ) := by
      have hW' : 1≤W := hW
      exact_mod_cast hW'
    have hgeo : GeometricIdeal parent before (fun i => (((x i).val:ℤ):ℚ)) y := by
      simpa only [Int.cast_natCast] using hy
    obtain ⟨z,hz,hout⟩ := width_interval_rational_to_integer parent before
      (W:ℤ) (fun i => ((x i).val:ℤ)) y hwi hx hgeo
    have hzB (i : Fin n) : (z i).toNat < HeightBound n W + 1 := by
      have he : z i≤(HeightBound n W:ℤ) := by
        rw [heightBound_cast n W hW]
        exact (hz i).2
      omega
    let f : Fin n → Fin (HeightBound n W + 1) := fun i => ⟨(z i).toNat,hzB i⟩
    refine ⟨f,(ideal_discrete_iff parent before _ _).mpr ?_⟩
    have he (i : Fin n) : (((f i).val:ℕ):ℚ) = (z i:ℚ) := by
      change ((z i).toNat:ℚ)=(z i:ℚ)
      exact_mod_cast Int.toNat_of_nonneg (hz i).1
    have hf : (fun i : Fin n => ((f i).val:ℚ)) = (fun i => (z i:ℚ)) := funext he
    rw [hf]
    simpa only [Int.cast_natCast] using hout
  · rintro ⟨z,hz⟩
    exact ⟨fun i => (z i).val,(ideal_discrete_iff _ _ _ _).mp hz⟩

-- Finite exact search predicate; labels/relations are externally supplied.
def BoundedGridExists (n W : ℕ) (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) : Prop :=
  ∃ x : Fin n → Fin W, ∃ z : Fin n → Fin (HeightBound n W+1),
    IdealDiscrete parent before (fun i => (x i).val) (fun i => (z i).val)

instance (n W : ℕ) (parent : Fin n → Fin n → Prop)
    (before : Fin n → Fin n → Fin n → Prop) [DecidableRel parent]
    [∀ p c d, Decidable (before p c d)] : Decidable (BoundedGridExists n W parent before) := by
  unfold BoundedGridExists
  infer_instance

theorem rational_grid_bounded_iff (n W : ℕ) (hW : 0<W)
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop) :
    (∃ x : Fin n → Fin W, ∃ y : PosFun n,
      GeometricIdeal parent before (fun i => (x i).val) y) ↔
      BoundedGridExists n W parent before := by
  constructor
  · rintro ⟨x,y,hy⟩
    exact ⟨x,(fixed_columns_bounded_iff hW parent before x).mp ⟨y,hy⟩⟩
  · rintro ⟨x,z,hz⟩
    exact ⟨x,(fixed_columns_bounded_iff hW parent before x).mpr ⟨z,hz⟩⟩


-- Exact exhaustive decidability, not an efficient search complexity claim.
def rationalGridDecidable (n W : ℕ) (hW : 0<W)
    (parent : Fin n → Fin n → Prop) (before : Fin n → Fin n → Fin n → Prop)
    [DecidableRel parent] [∀ p c d, Decidable (before p c d)] :
    Decidable (∃ x : Fin n → Fin W, ∃ y : PosFun n,
      GeometricIdeal parent before (fun i => (x i).val) y) :=
  if h : BoundedGridExists n W parent before then
    isTrue ((rational_grid_bounded_iff n W hW parent before).mpr h)
  else isFalse (fun hp => h ((rational_grid_bounded_iff n W hW parent before).mp hp))

end OPL168
