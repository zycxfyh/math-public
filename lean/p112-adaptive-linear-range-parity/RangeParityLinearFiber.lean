-- Independent candidate, UNCOMPILED. No claim on general cell-probe data structures.
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Hom.Defs

namespace RangeParityLinear
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem bit_toggle (a b : ZMod 2) :
    a + 1 = b ↔ a ≠ b := by
  have h : ∀ a b : ZMod 2, a + 1 = b ↔ a ≠ b := by decide
  exact h a b

-- Fixed transcript selects a linear observation fiber; any parity kernel
-- direction on which the target is 1 pairs correct and incorrect states.
theorem fixed_fiber_half [Fintype V] [DecidableEq W] (obs : V →+ W)
    (target : V →+ ZMod 2) (t : W) (b : ZMod 2)
    (v : V) (ho : obs v = 0) (hf : target v = 1) :
    let s := Finset.univ.filter (fun x : V => obs x = t)
    2 * (s.filter (fun x => target x = b)).card = s.card := by
  dsimp only
  let s := Finset.univ.filter (fun x : V => obs x = t)
  change 2 * (s.filter (fun x => target x = b)).card = s.card
  let e : V ≃ V :=
    { toFun := fun x => x + v
      invFun := fun x => x - v
      left_inv := fun x => add_sub_cancel_right x v
      right_inv := fun x => sub_add_cancel x v }
  have hcard :
      (s.filter (fun x => target x = b)).card =
        (s.filter (fun x => target x ≠ b)).card := by
    apply Finset.card_equiv e
    intro x
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change (obs x = t ∧ target x = b) ↔
      (obs (x + v) = t ∧ target (x + v) ≠ b)
    simp only [map_add, ho, add_zero, hf]
    have hh : target x + 1 ≠ b ↔ target x = b := by
      rw [Ne, bit_toggle, not_not]
    rw [hh]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := s) (fun x => target x = b)
  rw [← hcard] at hsum
  omega

-- Independent true witness on a four-state linear fiber corresponding to
-- observations of the first bit, predictions of the second bit.
example :
    2 * ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
      (fun x => x.1 = 1 ∧ x.2 = 0)).card =
    ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter
      (fun x => x.1 = 1)).card := by decide
end RangeParityLinear
