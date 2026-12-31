-- UNCOMPILED. Imports preceding two thin candidate modules.
import RangeParityLinearFiber
import RangeParityAdaptiveFiber
namespace RangeParityLinear
variable {V : Type*} [AddCommGroup V]

-- A reached leaf's uniform conditional error is exactly one half if a
-- target-changing direction annihilates every form in its actual transcript.
theorem adaptive_fiber_half [Fintype V] [DecidableEq (Form V)]
    (T : ReadTree V) (target : Form V) (x v : V)
    (h : ∀ p ∈ T.trace x, p.1 v = 0) (hf : target v = 1) :
    let s := Finset.univ.filter (fun y : V => T.trace y = T.trace x)
    2 * (s.filter (fun y => target y = T.run y)).card = s.card := by
  dsimp only
  let s := Finset.univ.filter (fun y : V => T.trace y = T.trace x)
  change 2 * (s.filter (fun y => target y = T.run y)).card = s.card
  let e : V ≃ V :=
    { toFun := fun y => y + v
      invFun := fun y => y - v
      left_inv := fun y => add_sub_cancel_right y v
      right_inv := fun y => sub_add_cancel y v }
  have preserve (y : V) : T.trace (y + v) = T.trace x ↔ T.trace y = T.trace x := by
    rw [T.trace_fiber_iff x (y+v), T.trace_fiber_iff x y]
    constructor <;> intro hz p hp
    · simpa only [map_add, h p hp, add_zero] using hz p hp
    · simpa only [map_add, h p hp, add_zero] using hz p hp
  have leaf_same (y : V) (hy : T.trace y = T.trace x) : T.run y = T.run x :=
    (T.same_if x y ((T.trace_fiber_iff x y).mp hy)).2
  have hcard :
      (s.filter (fun y => target y = T.run y)).card =
        (s.filter (fun y => target y ≠ T.run y)).card := by
    apply Finset.card_equiv e
    intro y
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change (T.trace y = T.trace x ∧ target y = T.run y) ↔
      (T.trace (y+v) = T.trace x ∧ target (y+v) ≠ T.run (y+v))
    constructor
    · rintro ⟨hy, hb⟩
      have hplus := (preserve y).mpr hy
      refine ⟨hplus, ?_⟩
      rw [map_add, hf, leaf_same _ hplus, Ne, bit_toggle, not_not]
      simpa only [leaf_same _ hy] using hb
    · rintro ⟨hplus, hb⟩
      have hy := (preserve y).mp hplus
      refine ⟨hy, ?_⟩
      rw [map_add, hf, leaf_same _ hplus, Ne, bit_toggle, not_not] at hb
      simpa only [leaf_same _ hy] using hb
  have hsum := Finset.card_filter_add_card_filter_not
    (s := s) (fun y => target y = T.run y)
  rw [← hcard] at hsum
  omega
end RangeParityLinear
