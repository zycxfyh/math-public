/- STATIC candidate, uncompiled: exact integer two-point signed
   connectedness identity, not an infinite volume or exponent theorem. -/
import PC1540Kempe
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Init.Omega
namespace PC1540
open scoped BigOperators
variable {V : Type*}

noncomputable def weighted (r : V → V → Prop) (g : (V → Colour) → Int)
    (f : V → Colour) : Int := by
  classical
  exact if Proper r f then g f else 0

noncomputable def moment [Fintype V] (r : V → V → Prop)
    (g : (V → Colour) → Int) : Int := by
  classical
  exact ∑ f : V → Colour, weighted r g f

theorem moment_congr [Fintype V] (r : V → V → Prop)
    {g h : (V → Colour) → Int} (he : ∀ f, g f = h f) :
    moment r g = moment r h := congrArg (moment r) (funext he)

theorem moment_add [Fintype V] (r : V → V → Prop)
    (g h : (V → Colour) → Int) :
    moment r (fun f => g f + h f) = moment r g + moment r h := by
  classical
  unfold moment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hp : Proper r f <;> simp [weighted,hp]

theorem moment_zero [Fintype V] (r : V → V → Prop) :
    moment r (fun _ => 0) = 0 := by
  classical
  unfold moment
  apply Finset.sum_eq_zero
  intro f _
  by_cases hp : Proper r f <;> simp [weighted,hp]

theorem moment_permute [Fintype V] (r : V → V → Prop)
    (e : Equiv.Perm (V → Colour)) (hp : ∀ f, Proper r (e f) ↔ Proper r f)
    (g : (V → Colour) → Int) :
    moment r (fun f => g (e f)) = moment r g := by
  classical
  unfold moment
  apply Fintype.sum_equiv e
  intro f
  by_cases h : Proper r f
  · simp [weighted,h,(hp f).2 h]
  · have h' : ¬ Proper r (e f) := fun hh => h ((hp f).1 hh)
    simp [weighted,h,h']

def charOne (u v : V) (f : V → Colour) : Int := sign (f u).1 (f v).1
def charTwo (u v : V) (f : V → Colour) : Int := sign (f u).2 (f v).2
def charThree (u v : V) (f : V → Colour) : Int :=
  sign (bitXor (f u).1 (f u).2) (bitXor (f v).1 (f v).2)

theorem first_moment_eq_second [Fintype V] (r : V → V → Prop) (u v : V) :
    moment r (charOne u v) = moment r (charTwo u v) := by
  symm
  exact moment_permute r (relabel swapColour) (relabel_proper_iff r swapColour)
    (charOne u v)

theorem third_moment_eq_second [Fintype V] (r : V → V → Prop) (u v : V) :
    moment r (charThree u v) = moment r (charTwo u v) :=
  moment_permute r (relabel shearColour) (relabel_proper_iff r shearColour)
    (charTwo u v)

theorem centered_moment [Fintype V] (r : V → V → Prop) (u v : V) :
    moment r (fun f => centered (f u) (f v)) = 3 * moment r (charTwo u v) := by
  calc
    _ = moment r (fun f => (charOne u v f + charTwo u v f) + charThree u v f) :=
      moment_congr r (fun f => three_characters (f u) (f v))
    _ = 3 * moment r (charTwo u v) := by
      rw [moment_add,moment_add,first_moment_eq_second,third_moment_eq_second]
      omega

noncomputable def signedConnected (r : V → V → Prop) (u v : V)
    (f : V → Colour) : Int := by
  classical
  exact if InComponent r (first f) u v then charTwo u v f else 0

noncomputable def signedDisconnected (r : V → V → Prop) (u v : V)
    (f : V → Colour) : Int := by
  classical
  exact if InComponent r (first f) u v then 0 else charTwo u v f

theorem disconnected_switch (r : V → V → Prop) (u v : V) (f : V → Colour) :
    signedDisconnected r u v (componentFlip r u f) = -signedDisconnected r u v f := by
  classical
  unfold signedDisconnected
  rw [flip_first]
  by_cases h : InComponent r (first f) u v
  · simp [h]
  · have hu : InComponent r (first f) u u := component_refl r (first f) u
    simp only [if_neg h,charTwo,componentFlip,if_pos hu]
    exact sign_flip_left _ _

theorem disconnected_moment_zero [Fintype V] (r : V → V → Prop)
    (hs : ∀ a b, r a b → r b a) (u v : V) :
    moment r (signedDisconnected r u v) = 0 := by
  have h := moment_permute r (flipPerm r u) (flip_proper_iff hs u)
    (signedDisconnected r u v)
  have hz : moment r (fun f => signedDisconnected r u v f +
      signedDisconnected r u v (componentFlip r u f)) = 0 := by
    calc
      _ = moment r (fun _ => 0) := moment_congr r (fun f => by
        rw [disconnected_switch]
        omega)
      _ = 0 := moment_zero r
  rw [moment_add] at hz
  change moment r (fun f => signedDisconnected r u v (componentFlip r u f)) =
    moment r (signedDisconnected r u v) at h
  rw [h] at hz
  omega

theorem second_moment_eq_signed [Fintype V] (r : V → V → Prop)
    (hs : ∀ a b, r a b → r b a) (u v : V) :
    moment r (charTwo u v) = moment r (signedConnected r u v) := by
  calc
    _ = moment r (fun f => signedConnected r u v f + signedDisconnected r u v f) :=
      moment_congr r (fun f => by
        classical
        by_cases h : InComponent r (first f) u v <;>
          simp [signedConnected,signedDisconnected,h])
    _ = _ := by rw [moment_add,disconnected_moment_zero r hs u v,add_zero]

/-- Integer count identity, valid even for an empty coloring set.
  On a nonempty ensemble divide by four times its cardinality.
  No unsigned connectivity or infinite-volume asymptotic assertion. -/
theorem finite_signed_connectivity_identity [Fintype V] (r : V → V → Prop)
    (hs : ∀ a b, r a b → r b a) (u v : V) :
    moment r (fun f => centered (f u) (f v)) = 3 * moment r (signedConnected r u v) := by
  rw [centered_moment,second_moment_eq_signed r hs u v]

/-- The finite sample space of proper four-colorings, with actual graph
  adjacency and no supplied list of trusted colorings. -/
noncomputable def goodSet [Fintype V] (r : V → V → Prop) : Finset (V → Colour) := by
  classical
  exact Finset.univ.filter (Proper r)

noncomputable def goodSubset [Fintype V] (r : V → V → Prop)
    (p : (V → Colour) → Prop) : Finset (V → Colour) := by
  classical
  exact (goodSet r).filter p

noncomputable def indicator {A : Type*} (p : A → Prop) (a : A) : Int := by
  classical
  exact if p a then 1 else 0

theorem moment_eq_sum [Fintype V] (r : V → V → Prop)
    (g : (V → Colour) → Int) :
    moment r g = ∑ f ∈ goodSet r, g f := by
  classical
  unfold moment weighted goodSet
  rw [Finset.sum_filter]

theorem moment_indicator [Fintype V] (r : V → V → Prop)
    (p : (V → Colour) → Prop) :
    moment r (indicator p) = ((goodSubset r p).card : Int) := by
  classical
  rw [moment_eq_sum]
  unfold indicator goodSubset
  rw [← Finset.sum_filter,Finset.sum_const]
  simp

theorem moment_one [Fintype V] (r : V → V → Prop) :
    moment r (fun _ => 1) = ((goodSet r).card : Int) := by
  classical
  rw [moment_eq_sum,Finset.sum_const]
  simp

def sameColour (u v : V) (f : V → Colour) : Prop := f u = f v

def connectedEqual (r : V → V → Prop) (u v : V) (f : V → Colour) : Prop :=
  InComponent r (first f) u v ∧ (f u).2 = (f v).2

def connectedOpposite (r : V → V → Prop) (u v : V) (f : V → Colour) : Prop :=
  InComponent r (first f) u v ∧ (f u).2 ≠ (f v).2

theorem centered_count [Fintype V] (r : V → V → Prop) (u v : V) :
    moment r (fun f => centered (f u) (f v)) =
      4 * ((goodSubset r (sameColour u v)).card : Int) - (goodSet r).card := by
  have hp : ∀ f : V → Colour, centered (f u) (f v) + 1 =
      indicator (sameColour u v) f + indicator (sameColour u v) f +
      indicator (sameColour u v) f + indicator (sameColour u v) f := by
    intro f
    classical
    by_cases h : f u = f v <;> simp [centered,indicator,sameColour,h]
  have h := moment_congr r hp
  simp only [moment_add,moment_indicator,moment_one] at h
  omega

theorem signed_count [Fintype V] (r : V → V → Prop) (u v : V) :
    moment r (signedConnected r u v) =
      ((goodSubset r (connectedEqual r u v)).card : Int) -
      (goodSubset r (connectedOpposite r u v)).card := by
  have hp : ∀ f : V → Colour, signedConnected r u v f +
      indicator (connectedOpposite r u v) f =
      indicator (connectedEqual r u v) f := by
    intro f
    classical
    by_cases h : InComponent r (first f) u v <;>
      by_cases he : (f u).2 = (f v).2 <;>
      simp [signedConnected,indicator,connectedEqual,connectedOpposite,charTwo,sign,h,he]
  have h := moment_congr r hp
  simp only [moment_add,moment_indicator] at h
  omega

/-- Exact finite cardinalities; for nonempty goodSet this says
  P(f u = f v) − 1/4 = (3/4)(P(connectedEqual) − P(connectedOpposite)).
  No assertion of a power law or weak-limit behavior. -/
theorem finite_count_identity [Fintype V] (r : V → V → Prop)
    (hs : ∀ a b, r a b → r b a) (u v : V) :
    4 * ((goodSubset r (sameColour u v)).card : Int) - (goodSet r).card =
    3 * (((goodSubset r (connectedEqual r u v)).card : Int) -
      (goodSubset r (connectedOpposite r u v)).card) := by
  rw [← centered_count, ← signed_count]
  exact finite_signed_connectivity_identity r hs u v

end PC1540
