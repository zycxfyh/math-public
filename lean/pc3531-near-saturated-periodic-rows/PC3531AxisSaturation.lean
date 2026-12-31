/- Paper-level candidate, UNCOMPILED.
Direct finite consequence of Feldheim--Peled slope framework.
No proof of global torus lift or infinite Gibbs-state classification. -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace PC3531
open scoped BigOperators

theorem sum_saturates_one {I : Type*} (s : Finset I) (f : I → ℤ)
    (hu : ∀ i ∈ s, f i ≤ 1)
    (he : (∑ i ∈ s, f i) = (s.card : ℤ)) :
    ∀ i ∈ s, f i=1 := by
  intro i hi
  by_contra hn
  have hlt : f i<1 := lt_of_le_of_ne (hu i hi) hn
  have h := Finset.sum_lt_sum hu ⟨i,hi,hlt⟩
  simp [he] at h

theorem signed_sum_saturation {I : Type*} (s : Finset I) (f : I → ℤ)
    (ε : ℤ) (hε : ε=1 ∨ ε= -1)
    (hf : ∀ i ∈ s, f i=1 ∨ f i= -1)
    (he : (∑ i ∈ s, f i) = ε*(s.card : ℤ)) :
    ∀ i ∈ s, f i=ε := by
  have hu : ∀ i ∈ s, ε*f i ≤ 1 := by
    intro i hi
    rcases hε with h|h <;> rcases hf i hi with h'|h' <;> simp [h,h']
  have he' : (∑ i ∈ s, ε*f i) = (s.card : ℤ) := by
    rw [← Finset.mul_sum,he]
    rcases hε with h|h <;> simp [h]
  intro i hi
  have h := sum_saturates_one s (fun j => ε*f j) hu he' i hi
  rcases hε with hh|hh <;> simp [hh] at h ⊢ <;> omega

/- Nat-indexed periodic axis is the periodic-coordinate representation of a
finite cyclic coordinate; the other coordinates and adjacency are generic.
The signed winding premise is given on parallel oriented cycles, not derived
from a global topological lifting theorem. -/
variable {X : Type*}
abbrev Color := ZMod 3
abbrev AxisColor (X : Type*) := ℕ → X → Color

theorem saturated_axis_increment (n : ℕ) (hn : 0<n)
    (c : AxisColor X) (δ : ℕ → X → ℤ) (ε : ℤ)
    (hε : ε=1 ∨ ε= -1)
    (hstep : ∀ a x, δ a x=1 ∨ δ a x= -1)
    (hcompat : ∀ a x, c (a+1) x = c a x + (δ a x : Color))
    (hw : ∀ a x, (∑ k ∈ Finset.range n, δ (a+k) x) = ε*(n:ℤ)) :
    ∀ a x, c (a+1) x=c a x+(ε:Color) := by
  intro a x
  have hh := signed_sum_saturation (Finset.range n)
    (fun k => δ (a+k) x) ε hε (fun k _ => hstep (a+k) x)
    (by simpa using hw a x)
  have e : δ a x=ε := by
    simpa using hh 0 (Finset.mem_range.mpr hn)
  rw [hcompat,e]

theorem axis_linear (c : AxisColor X) (ε : ℤ)
    (h : ∀ a x, c (a+1) x=c a x+(ε:Color)) :
    ∀ a x, c a x=c 0 x+(a:Color)*(ε:Color) := by
  intro a x
  induction a with
  | zero => simp
  | succ a ih =>
    rw [h,ih]
    push_cast
    ring

def extendAxis (ε : ℤ) (g : X → Color) : AxisColor X :=
  fun a x => g x+(a:Color)*(ε:Color)

def SectorAxis (n : ℕ) (ε : ℤ) (R : X → X → Prop) (c : AxisColor X) : Prop :=
  (∀ a x, c (a+n) x=c a x) ∧
  (∀ a x, c (a+1) x=c a x+(ε:Color)) ∧
  (∀ a x y, R x y → c a x≠c a y)

def BaseColor (R : X → X → Prop) (g : X → Color) : Prop :=
  ∀ x y, R x y → g x≠g y

/-- Exact restriction/extension bijection at an axis with fixed saturated sign.
Compatibility is explicitly n ε ≡0 mod3. The original color-preserving
period is essential, not merely a quasi-periodic integer representation. -/
def axisSectorEquiv (n : ℕ) (ε : ℤ) (R : X → X → Prop)
    (hperiod : (n:Color)*(ε:Color)=0) :
    {c : AxisColor X // SectorAxis n ε R c} ≃
      {g : X → Color // BaseColor R g} where
  toFun c := ⟨c.val 0, fun x y hr => c.property.2.2 0 x y hr⟩
  invFun g := ⟨extendAxis ε g.val, by
    refine ⟨?_,?_,?_⟩
    · intro a x
      simp [extendAxis, Nat.cast_add,add_mul,hperiod]
    · intro a x
      simp [extendAxis,Nat.cast_add,add_mul,add_assoc]
    · intro a x y hr h
      apply g.property x y hr
      exact add_right_cancel h⟩
  left_inv c := by
    apply Subtype.ext
    funext a x
    exact (axis_linear c.val ε c.property.2.1 a x).symm
  right_inv g := by
    apply Subtype.ext
    funext x
    simp [extendAxis]

theorem saturated_sector_period_necessary [Nonempty X]
    (n : ℕ) (ε : ℤ) (R : X → X → Prop)
    (c : AxisColor X) (hc : SectorAxis n ε R c) :
    (n:Color)*(ε:Color)=0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have he := hc.1 0 x
  simp only [zero_add] at he
  rw [axis_linear c ε hc.2.1 n x] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem saturated_period_dvd_three [Nonempty X]
    (n : ℕ) (ε : ℤ) (R : X → X → Prop)
    (c : AxisColor X) (hε : ε=1 ∨ ε= -1)
    (hc : SectorAxis n ε R c) : 3 ∣ n := by
  have h := saturated_sector_period_necessary n ε R c hc
  have hn : (n : Color)=0 := by
    rcases hε with hε|hε <;> simpa [hε] using h
  exact (ZMod.natCast_eq_zero_iff n 3).mp hn

theorem saturated_even_period_dvd_six [Nonempty X]
    (n : ℕ) (ε : ℤ) (R : X → X → Prop)
    (c : AxisColor X) (hε : ε=1 ∨ ε= -1) (hn : 2 ∣ n)
    (hc : SectorAxis n ε R c) : 6 ∣ n := by
  have h3 := saturated_period_dvd_three n ε R c hε hc
  omega

end PC3531
