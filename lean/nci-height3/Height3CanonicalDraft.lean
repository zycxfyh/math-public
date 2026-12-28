/- UNCOMPILED M3 draft: existence and uniqueness of the original recurrence.
   No claimed kernel result. Reuses actual finite enumeration, not an assumed
   bottom coefficient or a new axiom. -/
import Height3BottomDraft
set_option autoImplicit false

namespace NCIHeight3.Poset
variable {α : Type} [DecidableEq α]

def nonBottomValue (P : FiniteBoundedPoset α) (x : α) : Int :=
  if x = P.top then 1 else if coatomB P x then -1 else (degree P x : Int) - 1

def canonicalMu (P : FiniteBoundedPoset α) (x : α) : Int :=
  if x = P.bot ∧ x ≠ P.top then
    -(weighted P.elems (aboveB P x) (nonBottomValue P))
  else nonBottomValue P x

theorem strictUpperNotBottom (P : FiniteBoundedPoset α) {x y : α}
    (h : Lt P x y) : y ≠ P.bot := by
  intro he
  subst y
  exact h.2 (P.antisymm x P.bot h.1 (P.bot_le x))

theorem nonBottomTop (P : FiniteBoundedPoset α) :
    nonBottomValue P P.top = 1 := by simp [nonBottomValue]

theorem nonBottomCoatom (P : FiniteBoundedPoset α) {x : α}
    (hx : Coatom P x) : nonBottomValue P x = -1 := by
  have h := (coatomBIff P x).mpr hx
  simp [nonBottomValue, hx.1, h]

theorem nonBottomInterior (P : FiniteBoundedPoset α) {x : α}
    (hx : InteriorAtom P x) :
    nonBottomValue P x = (degree P x : Int)-1 := by
  have hc : coatomB P x = false := by
    cases h : coatomB P x
    · rfl
    · exact False.elim (hx.2.2 ((coatomBIff P x).mp h))
  simp [nonBottomValue, hx.2.1, hc]

theorem weightedAboveCoatom (P : FiniteBoundedPoset α) (f : α → Int)
    {c : α} (hc : Coatom P c) :
    weighted P.elems (aboveB P c) f = f P.top := by
  have hpred : ∀ y ∈ P.elems, aboveB P c y = decide (y = P.top) := by
    intro y _
    by_cases hy : y = P.top
    · subst y
      have h := (aboveBIff P c P.top).mpr (ltTop P hc.1)
      simp [h]
    · cases h : aboveB P c y
      · simp [hy]
      · exact False.elim (hy (hc.2 y ((aboveBIff P c y).mp h)))
  rw [weightedPredCongr P.elems (aboveB P c) (fun y => decide (y = P.top)) f hpred,
      weightedSingleton P.elems P.nodup P.top (P.complete P.top) f]

theorem weightedAboveInterior (P : FiniteBoundedPoset α) (height : HeightThree P)
    (f : α → Int) (hf : ∀ c, Coatom P c → f c = -1)
    {a : α} (ha : InteriorAtom P a) :
    weighted P.elems (aboveB P a) f = f P.top - (degree P a : Int) := by
  let p := aboveB P a
  let q : α → Bool := fun y => decide (y = P.top)
  have htop : weighted P.elems (fun y => p y && q y) f = f P.top := by
    have hpred : ∀ y ∈ P.elems, (p y && q y) = q y := by
      intro y _
      by_cases hy : y = P.top
      · subst y
        have h := (aboveBIff P a P.top).mpr (ltTop P ha.2.1)
        simp [p, q, h]
      · simp [q, hy]
    rw [weightedPredCongr P.elems (fun y => p y && q y) q f hpred]
    change weighted P.elems (fun y => decide (y = P.top)) f = _
    rw [weightedSingleton P.elems P.nodup P.top (P.complete P.top) f]
  have hrest : weighted P.elems (fun y => p y && !q y) f = -(degree P a : Int) := by
    change weighted P.elems (fun y => p y && !q y) f =
      -(P.elems.countP (fun y => p y && !q y) : Int)
    apply weightedNegOne
    intro y _ hy
    have h := Bool.and_eq_true_iff.mp hy
    have hlt := (aboveBIff P a y).mp h.1
    have hnt : y ≠ P.top := by
      intro he
      subst y
      simp [q] at h
    exact hf y (aboveInteriorAtomCoatom P height ha hlt hnt)
  have hs := weightedSplit P.elems p q f
  change weighted P.elems p f = _
  omega

theorem canonicalAbove (P : FiniteBoundedPoset α) (x : α) :
    weighted P.elems (aboveB P x) (canonicalMu P) =
      weighted P.elems (aboveB P x) (nonBottomValue P) := by
  apply weightedValueCongr
  intro y _ hy
  have h := strictUpperNotBottom P ((aboveBIff P x y).mp hy)
  simp [canonicalMu, h]

theorem canonicalMu_spec (P : FiniteBoundedPoset α) (height : HeightThree P) :
    Mobius P (canonicalMu P) := by
  constructor
  · simp [canonicalMu, nonBottomValue]
  · intro x hxt
    change canonicalMu P x = -(weighted P.elems (aboveB P x) (canonicalMu P))
    rw [canonicalAbove P x]
    by_cases hxb : x = P.bot
    · subst x
      simp [canonicalMu, hxt]
    · have hv : canonicalMu P x = nonBottomValue P x := by simp [canonicalMu, hxb]
      rw [hv]
      by_cases hc : Coatom P x
      · rw [nonBottomCoatom P hc, weightedAboveCoatom P (nonBottomValue P) hc,
            nonBottomTop P]
      · have ha : InteriorAtom P x := ⟨hxb, hxt, hc⟩
        rw [nonBottomInterior P ha,
            weightedAboveInterior P height (nonBottomValue P)
              (fun _ hy => nonBottomCoatom P hy) ha, nonBottomTop P]
        omega

theorem mobiusAgreeAwayBottom (P : FiniteBoundedPoset α) (height : HeightThree P)
    {f g : α → Int} (hf : Mobius P f) (hg : Mobius P g) {x : α}
    (hxb : x ≠ P.bot) : f x = g x := by
  by_cases hxt : x = P.top
  · subst x
    exact hf.1.trans hg.1.symm
  · by_cases hc : Coatom P x
    · exact (mobiusCoatom P f hf hc).trans (mobiusCoatom P g hg hc).symm
    · exact (mobiusInteriorAtom P height f hf ⟨hxb, hxt, hc⟩).trans
        (mobiusInteriorAtom P height g hg ⟨hxb, hxt, hc⟩).symm

theorem mobius_unique (P : FiniteBoundedPoset α) (height : HeightThree P)
    {mu : α → Int} (hm : Mobius P mu) : mu = canonicalMu P := by
  have hc := canonicalMu_spec P height
  funext x
  by_cases hxb : x = P.bot
  · subst x
    by_cases hbt : P.bot = P.top
    · rw [hbt, hm.1, hc.1]
    · have hmu := hm.2 P.bot hbt
      have hcanonical := hc.2 P.bot hbt
      change mu P.bot = -(weighted P.elems (aboveB P P.bot) mu) at hmu
      change canonicalMu P P.bot =
        -(weighted P.elems (aboveB P P.bot) (canonicalMu P)) at hcanonical
      have hsum : weighted P.elems (aboveB P P.bot) mu =
          weighted P.elems (aboveB P P.bot) (canonicalMu P) := by
        apply weightedValueCongr
        intro y _ hy
        exact mobiusAgreeAwayBottom P height hm hc
          (strictUpperNotBottom P ((aboveBIff P P.bot y).mp hy))
      rw [hmu, hcanonical, hsum]
  · exact mobiusAgreeAwayBottom P height hm hc hxb

#print axioms canonicalMu_spec
#print axioms mobius_unique
end NCIHeight3.Poset
