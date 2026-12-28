/- STATIC DRAFT, no kernel acceptance yet.
   Top-based Möbius recurrence at coatoms and noncoatom atoms.
   Uses only native List.filter/map/sum/countP. Bottom incidence/Fubini is
   intentionally separate and not assumed here. -/
import Init
import Height3PosetDraft
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α : Type}

def weighted (xs : List α) (p : α → Bool) (f : α → Int) : Int :=
  ((xs.filter p).map f).sum

theorem weightedCons (xs : List α) (x : α) (p : α → Bool) (f : α → Int) :
    weighted (x :: xs) p f = (if p x then f x else 0) + weighted xs p f := by
  cases h : p x <;> simp [weighted, h]

theorem weightedEmpty (xs : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = false) : weighted xs p f = 0 := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = false := by
      intro y hy
      exact h y (by simp [hy])
    simp [weightedCons, hx, ih ht]

theorem weightedPredCongr (xs : List α) (p q : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = q x) : weighted xs p f = weighted xs q f := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = q y := by
      intro y hy
      exact h y (by simp [hy])
    simp only [weightedCons, hx, ih ht]

theorem weightedSplit (xs : List α) (p q : α → Bool) (f : α → Int) :
    weighted xs p f = weighted xs (fun x => p x && q x) f +
      weighted xs (fun x => p x && !q x) f := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [weightedCons, hp, hq, ih] <;> omega

theorem weightedNegOne (xs : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = true → f x = -1) :
    weighted xs p f = -(xs.countP p : Int) := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, p y = true → f y = -1 := by
      intro y hy hp
      exact h y (by simp [hy]) hp
    cases hp : p x
    · simp [weightedCons, List.countP_cons, hp, ih ht]
    · have hx := h x (by simp) hp
      simp [weightedCons, List.countP_cons, hp, hx, ih ht, Int.natCast_add] <;> omega

section Decidable

variable [DecidableEq α]

/-- Count each actual vertex once: nodup and complete membership are used. -/
theorem weightedSingleton (xs : List α) (nd : xs.Nodup) (a : α) (ha : a ∈ xs)
    (f : α → Int) : weighted xs (fun x => decide (x = a)) f = f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    have nd' := List.nodup_cons.mp nd
    by_cases h : x = a
    · subst x
      have hp : ∀ y ∈ xs, decide (y = a) = false := by
        intro y hy
        have hne : y ≠ a := by
          intro he
          subst y
          exact nd'.1 hy
        simp [hne]
      have hz := weightedEmpty xs (fun x => decide (x = a)) f hp
      simp [weightedCons, hz]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      simp [weightedCons, h, ih nd'.2 ha']

/-- This is the count of strict upper interior vertices. For a noncoatom atom,
    the height-three lemma proves each of them is actually a coatom. -/
def degree (P : FiniteBoundedPoset α) (a : α) : Nat :=
  P.elems.countP (fun y => aboveB P a y && !(decide (y = P.top)))

theorem mobiusCoatom (P : FiniteBoundedPoset α) (mu : α → Int)
    (hm : Mobius P mu) {c : α} (hc : Coatom P c) : mu c = -1 := by
  have hpred : ∀ y ∈ P.elems, aboveB P c y = decide (y = P.top) := by
    intro y _
    by_cases hy : y = P.top
    · subst y
      have hab := (aboveBIff P c P.top).mpr (ltTop P hc.1)
      simp [hab]
    · cases hb : aboveB P c y
      · simp [hy]
      · exact False.elim (hy (hc.2 y ((aboveBIff P c y).mp hb)))
  have heq := hm.2 c hc.1
  change mu c = -(weighted P.elems (aboveB P c) mu) at heq
  rw [weightedPredCongr P.elems (aboveB P c) (fun y => decide (y = P.top)) mu hpred,
      weightedSingleton P.elems P.nodup P.top (P.complete P.top) mu,
      hm.1] at heq
  exact heq

theorem mobiusInteriorAtom (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) {a : α} (ha : InteriorAtom P a) :
    mu a = (degree P a : Int) - 1 := by
  let p := aboveB P a
  let q : α → Bool := fun y => decide (y = P.top)
  have htop : weighted P.elems (fun y => p y && q y) mu = 1 := by
    have hpred : ∀ y ∈ P.elems, (p y && q y) = q y := by
      intro y _
      by_cases hy : y = P.top
      · subst y
        have hab := (aboveBIff P a P.top).mpr (ltTop P ha.2.1)
        simp [p, q, hab]
      · simp [q, hy]
    rw [weightedPredCongr P.elems (fun y => p y && q y) q mu hpred]
    change weighted P.elems (fun y => decide (y = P.top)) mu = 1
    rw [weightedSingleton P.elems P.nodup P.top (P.complete P.top) mu, hm.1]
  have hrest : weighted P.elems (fun y => p y && !q y) mu = -(degree P a : Int) := by
    change weighted P.elems (fun y => p y && !q y) mu =
      -(P.elems.countP (fun y => p y && !q y) : Int)
    apply weightedNegOne
    intro y _ hy
    have hy' := Bool.and_eq_true_iff.mp hy
    have hlt : Lt P a y := (aboveBIff P a y).mp hy'.1
    have hne : y ≠ P.top := by
      intro he
      subst y
      simp [q] at hy'
    exact mobiusCoatom P mu hm (aboveInteriorAtomCoatom P height ha hlt hne)
  have hsplit := weightedSplit P.elems p q mu
  have hmu := hm.2 a ha.2.1
  change mu a = -(weighted P.elems p mu) at hmu
  omega

theorem degreeOneCancels (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) {a : α} (ha : InteriorAtom P a)
    (hd : degree P a = 1) : mu a = 0 := by
  have h := mobiusInteriorAtom P height mu hm ha
  rw [hd] at h
  omega

theorem sharedNonCancelling (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) {a : α} (ha : InteriorAtom P a)
    (hd : 2 ≤ degree P a) : mu a ≠ 0 := by
  have h := mobiusInteriorAtom P height mu hm ha
  omega

end Decidable

#print axioms weightedCons
#print axioms weightedEmpty
#print axioms weightedPredCongr
#print axioms weightedSplit
#print axioms weightedNegOne
#print axioms weightedSingleton
#print axioms mobiusCoatom
#print axioms mobiusInteriorAtom
#print axioms degreeOneCancels
#print axioms sharedNonCancelling

end NCIHeight3.Poset
