/- UNCOMPILED candidate. Actual affine coordinates, not an incidence axiom.
   Fixed p=100003 suffices for Wilhelm arXiv:2608.27416v2 Corollary 8.2.
   No enumeration of p^2 points or evaluation of huge finite types is needed. -/
import Height4PlaneSupportsDraft
set_option autoImplicit false

namespace NCIHeight4.Affine
open NCIHeight4
noncomputable section
attribute [local instance] Classical.propDecidable

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

inductive AffineLine (F : Type) where
  | vertical (x : F)
  | slope (m b : F)
  deriving DecidableEq, Fintype

def on : AffineLine F → F × F → Prop
  | .vertical x, q => q.1 = x
  | .slope m b, q => q.2 = m*q.1+b

def points (l : AffineLine F) : Finset (F × F) := Finset.univ.filter (on l)

theorem mem_points (l : AffineLine F) (q : F × F) :
    q ∈ points l ↔ on l q := by simp [points]

def lineThrough (q r : F × F) : AffineLine F :=
  if q.1 = r.1 then .vertical q.1 else
    let m := (r.2-q.2)/(r.1-q.1)
    .slope m (q.2-m*q.1)

theorem through_left (q r : F × F) : on (lineThrough q r) q := by
  unfold lineThrough
  split_ifs
  · rfl
  · dsimp [on]
    ring

theorem through_right (q r : F × F) : on (lineThrough q r) r := by
  unfold lineThrough
  split_ifs with hx
  · exact hx.symm
  · let m := (r.2-q.2)/(r.1-q.1)
    change r.2 = m*r.1 + (q.2-m*q.1)
    have hn : r.1-q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hm : m*(r.1-q.1) = r.2-q.2 := div_mul_cancel₀ _ hn
    calc
      r.2 = m*(r.1-q.1)+q.2 := by rw [hm]; ring
      _ = m*r.1+(q.2-m*q.1) := by ring

theorem unique_through (q r : F × F) (hne : q ≠ r)
    (l : AffineLine F) (hq : on l q) (hr : on l r) :
    l = lineThrough q r := by
  cases l with
  | vertical x =>
    change q.1 = x at hq
    change r.1 = x at hr
    simp [lineThrough, hq.trans hr.symm, hq, hr.symm]
  | slope m b =>
    change q.2 = m*q.1+b at hq
    change r.2 = m*r.1+b at hr
    have hx : q.1 ≠ r.1 := by
      intro he
      apply hne
      exact Prod.ext he (by rw [hq,hr,he])
    have hn : r.1-q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hm : (r.2-q.2)/(r.1-q.1) = m := by
      apply (div_eq_iff hn).2
      rw [hr,hq]
      ring
    have hb : q.2-m*q.1 = b := by rw [hq]; ring
    simp [lineThrough, hx, hm, hb]

theorem two_point_unique_line (q r : F × F) (h : q ≠ r) :
    ∃! l : AffineLine F, q ∈ points l ∧ r ∈ points l := by
  refine ⟨lineThrough q r, ⟨(mem_points _ _).mpr (through_left q r),
    (mem_points _ _).mpr (through_right q r)⟩, ?_⟩
  intro l hl
  exact unique_through q r h l ((mem_points _ _).mp hl.1) ((mem_points _ _).mp hl.2)

theorem distinct_lines_intersect_at_most_one (l k : AffineLine F) (h : l ≠ k) :
    (points l ∩ points k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro q hq r hr
  by_contra hqr
  have hq' := Finset.mem_inter.mp hq
  have hr' := Finset.mem_inter.mp hr
  have hl := unique_through q r hqr l ((mem_points _ _).mp hq'.1) ((mem_points _ _).mp hr'.1)
  have hk := unique_through q r hqr k ((mem_points _ _).mp hq'.2) ((mem_points _ _).mp hr'.2)
  exact h (hl.trans hk.symm)

def parameter (l : AffineLine F) : F ↪ F × F :=
  match l with
  | .vertical x => ⟨fun y => (x,y), fun _ _ h => congrArg Prod.snd h⟩
  | .slope m b => ⟨fun x => (x,m*x+b), fun _ _ h => congrArg Prod.fst h⟩

theorem points_as_map (l : AffineLine F) :
    points l = (Finset.univ : Finset F).map (parameter l) := by
  ext q
  rw [mem_points, Finset.mem_map]
  cases l with
  | vertical x =>
    constructor
    · intro h
      exact ⟨q.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
    · rintro ⟨y,_,hy⟩
      exact (congrArg Prod.fst hy).symm
  | slope m b =>
    constructor
    · intro h
      exact ⟨q.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩
    · rintro ⟨x,_,hx⟩
      have h1 : x=q.1 := congrArg Prod.fst hx
      have h2 : m*x+b=q.2 := congrArg Prod.snd hx
      rw [h1] at h2
      exact h2.symm

theorem line_card (l : AffineLine F) : (points l).card = Fintype.card F := by
  rw [points_as_map, Finset.card_map, Finset.card_univ]

def atPoint (q : F × F) : Option F ↪ AffineLine F :=
  ⟨fun v => match v with
     | none => .vertical q.1
     | some m => .slope m (q.2-m*q.1),
   by
     intro a b h
     cases a <;> cases b <;> simp_all⟩

def throughPoint (q : F × F) : Finset (AffineLine F) :=
  Finset.univ.filter (fun l => on l q)

theorem throughPoint_as_map (q : F × F) :
    throughPoint q = (Finset.univ : Finset (Option F)).map (atPoint q) := by
  ext l
  simp only [throughPoint, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  cases l with
  | vertical x =>
    constructor
    · intro h
      exact ⟨none, congrArg AffineLine.vertical h⟩
    · rintro ⟨a,ha⟩
      cases a with
      | none =>
        change AffineLine.vertical q.1 = .vertical x at ha
        exact AffineLine.vertical.inj ha
      | some n =>
        change AffineLine.slope n (q.2-n*q.1) = .vertical x at ha
        cases ha
  | slope m b =>
    constructor
    · intro h
      have hb : q.2-m*q.1 = b := by rw [show q.2=m*q.1+b from h]; ring
      exact ⟨some m, by
        change AffineLine.slope m (q.2-m*q.1) = .slope m b
        rw [hb]⟩
    · rintro ⟨a,ha⟩
      cases a with
      | none =>
        change AffineLine.vertical q.1 = .slope m b at ha
        cases ha
      | some n =>
        change AffineLine.slope n (q.2-n*q.1) = .slope m b at ha
        have h' : n=m ∧ q.2-n*q.1=b := AffineLine.slope.inj ha
        rw [← h'.1, ← h'.2]
        change q.2 = n*q.1+(q.2-n*q.1)
        ring

theorem point_degree (q : F × F) :
    (throughPoint q).card = Fintype.card F+1 := by
  rw [throughPoint_as_map, Finset.card_map, Finset.card_univ, Fintype.card_option]

/-- For the existence proof, endpoints need only be a subset of the marks:
    a blocked-line contradiction with no mark selected then follows. It is
    unnecessary to assert that every mark occurs in one of the chosen pairs.
    Exactly p-1 distinct unordered pairs are still necessary for mu(line)=0. -/
theorem selected_pairs_exists {X : Type} [DecidableEq X]
    (M : Finset X) (h : M.card = 449) :
    ∃ P : Finset (Finset X), P.card = 100002 ∧
      ∀ e ∈ P, e.card = 2 ∧ e ⊆ M := by
  have card : (M.powersetCard 2).card = 100576 := by
    rw [Finset.card_powersetCard, h, Nat.choose_two_right]
  have enough : 100002 ≤ (M.powersetCard 2).card := by omega
  obtain ⟨P,sub,hc⟩ := Finset.exists_subset_card_eq enough
  refine ⟨P,hc,?_⟩
  intro e he
  have hp := Finset.mem_powersetCard.mp (sub he)
  exact ⟨hp.2,hp.1⟩

theorem fixedPrime : Nat.Prime 100003 := by norm_num

end
end NCIHeight4.Affine
