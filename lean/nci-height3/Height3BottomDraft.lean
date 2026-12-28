/- STATIC DRAFT. Exact bottom coefficient, finite Bool classification and
   incidence double-sum. Not kernel-checked. No new mathematical assumptions
   beyond the original finite bounded poset and Mobius recurrence. -/
import Init
import Height3MobiusDraft
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α : Type} [DecidableEq α]

def coatomB (P : FiniteBoundedPoset α) (x : α) : Bool :=
  decide (x ≠ P.top) && P.elems.all (fun y => !aboveB P x y || decide (y = P.top))

theorem coatomBIff (P : FiniteBoundedPoset α) (x : α) :
    coatomB P x = true ↔ Coatom P x := by
  classical
  constructor
  · intro h
    have hs := Bool.and_eq_true_iff.mp h
    refine ⟨of_decide_eq_true hs.1, ?_⟩
    intro y hxy
    have h := List.all_eq_true.mp hs.2 y (P.complete y)
    have hab := (aboveBIff P x y).mpr hxy
    simpa [hab] using h
  · intro h
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [h.1], ?_⟩
    apply List.all_eq_true.mpr
    intro y _
    cases ha : aboveB P x y
    · simp
    · have hy := h.2 y ((aboveBIff P x y).mp ha)
      simp [hy]

def interiorB (P : FiniteBoundedPoset α) (x : α) : Bool :=
  aboveB P P.bot x && !(decide (x = P.top))

def atomB (P : FiniteBoundedPoset α) (x : α) : Bool :=
  interiorB P x && !coatomB P x

theorem interiorBIff (P : FiniteBoundedPoset α) (x : α) :
    interiorB P x = true ↔ x ≠ P.bot ∧ x ≠ P.top := by
  classical
  constructor
  · intro h
    have hh := Bool.and_eq_true_iff.mp h
    refine ⟨Ne.symm ((aboveBIff P P.bot x).mp hh.1).2, ?_⟩
    intro he
    simp [he] at hh
  · intro h
    have hab := (aboveBIff P P.bot x).mpr (botLt P h.1)
    simp [interiorB, hab, h.2]

theorem atomBIff (P : FiniteBoundedPoset α) (x : α) :
    atomB P x = true ↔ InteriorAtom P x := by
  classical
  constructor
  · intro h
    have hh := Bool.and_eq_true_iff.mp h
    have hi := (interiorBIff P x).mp hh.1
    refine ⟨hi.1, hi.2, ?_⟩
    intro hc
    have hc' := (coatomBIff P x).mpr hc
    simp [hc'] at hh
  · intro h
    have hi := (interiorBIff P x).mpr ⟨h.1, h.2.1⟩
    cases hc : coatomB P x
    · simp [atomB, hi, hc]
    · exact False.elim (h.2.2 ((coatomBIff P x).mp hc))

def sharedB (P : FiniteBoundedPoset α) (x : α) : Bool :=
  atomB P x && decide (2 ≤ degree P x)

theorem sharedBIff (P : FiniteBoundedPoset α) (x : α) :
    sharedB P x = true ↔ InteriorAtom P x ∧ 2 ≤ degree P x := by
  simp [sharedB, Bool.and_eq_true_iff, atomBIff]

theorem degreePositive (P : FiniteBoundedPoset α) (height : HeightThree P)
    {a : α} (ha : InteriorAtom P a) : 1 ≤ degree P a := by
  obtain ⟨c, hc, hle⟩ := coatomAbove P height ha.2.1
  have hne : a ≠ c := by
    intro he
    subst c
    exact ha.2.2 hc
  have hb := (aboveBIff P a c).mpr ⟨hle, hne⟩
  change 0 < P.elems.countP (fun y => aboveB P a y && !(decide (y=P.top)))
  apply List.countP_pos_iff.mpr
  exact ⟨c, P.complete c, by simp [hb, hc.1]⟩

theorem weightedValueCongr (xs : List α) (p : α → Bool) (f g : α → Int)
    (h : ∀ x ∈ xs, p x = true → f x = g x) :
    weighted xs p f = weighted xs p g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, p y = true → f y = g y := by
      intro y hy hp
      exact h y (by simp [hy]) hp
    cases hp : p x
    · simp [weightedCons, hp, ih ht]
    · have hx := h x (by simp) hp
      simp [weightedCons, hp, hx, ih ht]

theorem weightedAdd (xs : List α) (p : α → Bool) (f g : α → Int) :
    weighted xs p (fun x => f x + g x) =
      weighted xs p f + weighted xs p g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    cases hp : p x <;> simp [weightedCons, hp, ih] <;> omega

theorem weightedZeroValue (xs : List α) (p : α → Bool) (f : α → Int)
    (h : ∀ x ∈ xs, p x = true → f x = 0) : weighted xs p f = 0 := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, p y = true → f y = 0 := by
      intro y hy hp
      exact h y (by simp [hy]) hp
    cases hp : p x
    · simp [weightedCons, hp, ih ht]
    · have hx := h x (by simp) hp
      simp [weightedCons, hp, hx, ih ht]

/-- Sum and counts arising from actual native finite enumeration. -/
def mCoatoms (P : FiniteBoundedPoset α) : Nat := P.elems.countP (coatomB P)
def nShared (P : FiniteBoundedPoset α) : Nat := P.elems.countP (sharedB P)
def edgesByAtom (P : FiniteBoundedPoset α) : Int :=
  weighted P.elems (sharedB P) (fun x => (degree P x : Int))

/-- μ(bottom)=m+N−1−Σ_shared degree, provided bottom is neither top nor a coatom.
    The other cases have direct one-leaf/empty winners. -/
theorem mobiusBottomByAtom (P : FiniteBoundedPoset α) (height : HeightThree P)
    (mu : α → Int) (hm : Mobius P mu) (hbt : P.bot ≠ P.top)
    (hbc : ¬ Coatom P P.bot) :
    mu P.bot = (mCoatoms P : Int) + (nShared P : Int) - 1 - edgesByAtom P := by
  let p := aboveB P P.bot
  let q : α → Bool := fun y => decide (y = P.top)
  have htop : weighted P.elems (fun y => p y && q y) mu = 1 := by
    have he : ∀ y ∈ P.elems, (p y && q y) = q y := by
      intro y _
      by_cases hy : y = P.top
      · subst y
        have hp := (aboveBIff P P.bot P.top).mpr (ltTop P hbt)
        simp [p, q, hp]
      · simp [q, hy]
    rw [weightedPredCongr P.elems (fun y => p y && q y) q mu he]
    change weighted P.elems (fun x => decide (x=P.top)) mu = 1
    rw [weightedSingleton P.elems P.nodup P.top (P.complete P.top) mu, hm.1]
  have hs := weightedSplit P.elems p q mu
  change weighted P.elems p mu =
    weighted P.elems (fun y => p y && q y) mu + weighted P.elems (interiorB P) mu at hs
  have hi := weightedSplit P.elems (interiorB P) (coatomB P) mu
  change weighted P.elems (interiorB P) mu =
    weighted P.elems (fun y => interiorB P y && coatomB P y) mu +
    weighted P.elems (atomB P) mu at hi
  have hc : weighted P.elems (fun y => interiorB P y && coatomB P y) mu =
      -(mCoatoms P : Int) := by
    have he : ∀ y ∈ P.elems, (interiorB P y && coatomB P y) = coatomB P y := by
      intro y _
      cases hb : coatomB P y
      · simp [hb]
      · have h := (coatomBIff P y).mp hb
        have hnb : y ≠ P.bot := by
          intro he
          subst y
          exact hbc h
        have hib := (interiorBIff P y).mpr ⟨hnb, h.1⟩
        simp [hb, hib]
    rw [weightedPredCongr P.elems (fun y => interiorB P y && coatomB P y) (coatomB P) mu he]
    change weighted P.elems (coatomB P) mu = -(P.elems.countP (coatomB P) : Int)
    apply weightedNegOne
    intro y _ hy
    exact mobiusCoatom P mu hm ((coatomBIff P y).mp hy)
  let share : α → Bool := fun y => decide (2 ≤ degree P y)
  have ha := weightedSplit P.elems (atomB P) share mu
  change weighted P.elems (atomB P) mu = weighted P.elems (sharedB P) mu +
    weighted P.elems (fun y => atomB P y && !share y) mu at ha
  have hpv : weighted P.elems (fun y => atomB P y && !share y) mu = 0 := by
    apply weightedZeroValue
    intro y _ hy
    have hy' := Bool.and_eq_true_iff.mp hy
    have atom := (atomBIff P y).mp hy'.1
    have hd := degreePositive P height atom
    have hlt : ¬ 2 ≤ degree P y := by
      intro he
      simp [share, he] at hy'
    exact degreeOneCancels P height mu hm atom (by omega)
  have hshared : weighted P.elems (sharedB P) mu =
      edgesByAtom P - (nShared P : Int) := by
    rw [weightedValueCongr P.elems (sharedB P) mu
      (fun y => (degree P y : Int) + (-1)) (by
        intro y _ hy
        have atom := ((sharedBIff P y).mp hy).1
        have h := mobiusInteriorAtom P height mu hm atom
        omega)]
    rw [weightedAdd]
    have hneg := weightedNegOne P.elems (sharedB P) (fun _ => -1) (by simp)
    rw [hneg]
    simp [edgesByAtom, nShared, Int.sub_eq_add_neg]
  have hmu := hm.2 P.bot hbt
  change mu P.bot = -(weighted P.elems p mu) at hmu
  omega

#print axioms coatomBIff
#print axioms interiorBIff
#print axioms atomBIff
#print axioms sharedBIff
#print axioms degreePositive
#print axioms weightedValueCongr
#print axioms weightedAdd
#print axioms weightedZeroValue
#print axioms mobiusBottomByAtom

end NCIHeight3.Poset
