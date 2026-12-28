/- STATIC DRAFT: explicit finite incidence double-sum, no unchecked equality
   between degree totals and coatom neighbour totals. Not kernel-checked. -/
import Init
import Height3BottomDraft
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α β : Type}

def sumMap (xs : List α) (f : α → Int) : Int := (xs.map f).sum

theorem sumMapCongr (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : sumMap xs f = sumMap xs g := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, f y = g y := by
      intro y hy
      exact h y (by simp [hy])
    simp only [sumMap, List.map_cons, List.sum_cons, hx] at *
    rw [ih ht]

theorem sumMapZero (xs : List α) : sumMap xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simpa [sumMap] using ih

theorem sumMapAdd (xs : List α) (f g : α → Int) :
    sumMap xs (fun x => f x + g x) = sumMap xs f + sumMap xs g := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    simp only [sumMap, List.map_cons, List.sum_cons] at *
    omega

theorem sumTranspose (xs : List α) (ys : List β) (f : α → β → Int) :
    sumMap xs (fun x => sumMap ys (f x)) =
      sumMap ys (fun y => sumMap xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumMap ys (fun _ => 0)
    exact (sumMapZero ys).symm
  | cons a xs ih =>
    calc
      _ = sumMap ys (f a) + sumMap xs (fun x => sumMap ys (f x)) := by
        simp [sumMap]
      _ = sumMap ys (f a) + sumMap ys (fun y => sumMap xs (fun x => f x y)) := by
        rw [ih]
      _ = sumMap ys (fun y => f a y + sumMap xs (fun x => f x y)) :=
        (sumMapAdd ys (f a) (fun y => sumMap xs (fun x => f x y))).symm
      _ = _ := by
        apply sumMapCongr
        intro y _
        simp [sumMap]

theorem weightedIndicator (xs : List α) (p : α → Bool) (f : α → Int) :
    weighted xs p f = sumMap xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => simp [weighted, sumMap]
  | cons x xs ih =>
    simp only [weightedCons, sumMap, List.map_cons, List.sum_cons] at *
    rw [ih]

theorem countIndicator (xs : List α) (p : α → Bool) :
    (xs.countP p : Int) = sumMap xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => simp [sumMap]
  | cons x xs ih =>
    cases hp : p x <;>
      simp [List.countP_cons, hp, sumMap, Int.natCast_add] at * <;> omega

section Decidable

variable [DecidableEq α]

def incidentB (P : FiniteBoundedPoset α) (a c : α) : Bool :=
  aboveB P a c && !(decide (c = P.top))

def rCoatom (P : FiniteBoundedPoset α) (c : α) : Nat :=
  P.elems.countP (fun a => sharedB P a && incidentB P a c)

def edgesByCoatom (P : FiniteBoundedPoset α) : Int :=
  weighted P.elems (coatomB P) (fun c => (rCoatom P c : Int))

def edgeWeight (P : FiniteBoundedPoset α) (a c : α) : Int :=
  if sharedB P a && coatomB P c && incidentB P a c then 1 else 0

theorem incidentSharedImpliesCoatom (P : FiniteBoundedPoset α)
    (height : HeightThree P) {a c : α}
    (ha : sharedB P a = true) (hc : incidentB P a c = true) : coatomB P c = true := by
  have ha' := ((sharedBIff P a).mp ha).1
  have hc' := Bool.and_eq_true_iff.mp hc
  have hlt := (aboveBIff P a c).mp hc'.1
  have hnt : c ≠ P.top := by
    intro he
    subst c
    simp at hc'
  exact (coatomBIff P c).mpr (aboveInteriorAtomCoatom P height ha' hlt hnt)

theorem rowSumDegree (P : FiniteBoundedPoset α) (height : HeightThree P) (a : α) :
    sumMap P.elems (edgeWeight P a) =
      (if sharedB P a then (degree P a : Int) else 0) := by
  cases ha : sharedB P a
  · have h : sumMap P.elems (edgeWeight P a) = sumMap P.elems (fun _ => 0) := by
      apply sumMapCongr
      intro c _
      simp [edgeWeight, ha]
    simp [ha, h, sumMapZero]
  · have h : sumMap P.elems (edgeWeight P a) =
        sumMap P.elems (fun c => if incidentB P a c then 1 else 0) := by
      apply sumMapCongr
      intro c _
      cases hc : incidentB P a c
      · simp [edgeWeight, ha, hc]
      · have hco := incidentSharedImpliesCoatom P height ha hc
        simp [edgeWeight, ha, hc, hco]
    rw [h, ← countIndicator]
    rfl

theorem columnSumDegree (P : FiniteBoundedPoset α) (c : α) :
    sumMap P.elems (fun a => edgeWeight P a c) =
      (if coatomB P c then (rCoatom P c : Int) else 0) := by
  cases hc : coatomB P c
  · have h : sumMap P.elems (fun a => edgeWeight P a c) =
        sumMap P.elems (fun _ => 0) := by
      apply sumMapCongr
      intro a _
      simp [edgeWeight, hc]
    simp [hc, h, sumMapZero]
  · have h : sumMap P.elems (fun a => edgeWeight P a c) =
        sumMap P.elems (fun a => if sharedB P a && incidentB P a c then 1 else 0) := by
      apply sumMapCongr
      intro a _
      simp [edgeWeight, hc]
    rw [h, ← countIndicator]
    simp [hc, rCoatom]

theorem incidenceTotalsAgree (P : FiniteBoundedPoset α) (height : HeightThree P) :
    edgesByAtom P = edgesByCoatom P := by
  calc
    edgesByAtom P = sumMap P.elems (fun a => if sharedB P a then (degree P a : Int) else 0) :=
      weightedIndicator P.elems (sharedB P) (fun a => (degree P a : Int))
    _ = sumMap P.elems (fun a => sumMap P.elems (edgeWeight P a)) := by
      apply sumMapCongr
      intro a _
      exact (rowSumDegree P height a).symm
    _ = sumMap P.elems (fun c => sumMap P.elems (fun a => edgeWeight P a c)) :=
      sumTranspose P.elems P.elems (edgeWeight P)
    _ = sumMap P.elems (fun c => if coatomB P c then (rCoatom P c : Int) else 0) := by
      apply sumMapCongr
      intro c _
      exact columnSumDegree P c
    _ = edgesByCoatom P :=
      (weightedIndicator P.elems (coatomB P) (fun c => (rCoatom P c : Int))).symm

theorem mobiusBottomByCoatom (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hbc : ¬ Coatom P P.bot) :
    mu P.bot = (mCoatoms P : Int) + (nShared P : Int) - 1 - edgesByCoatom P := by
  rw [← incidenceTotalsAgree P height]
  exact mobiusBottomByAtom P height mu hm hbt hbc

end Decidable

#print axioms sumMapCongr
#print axioms sumMapZero
#print axioms sumMapAdd
#print axioms sumTranspose
#print axioms weightedIndicator
#print axioms countIndicator
#print axioms incidentSharedImpliesCoatom
#print axioms rowSumDegree
#print axioms columnSumDegree
#print axioms incidenceTotalsAgree
#print axioms mobiusBottomByCoatom

end NCIHeight3.Poset
