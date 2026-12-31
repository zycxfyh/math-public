-- UNCOMPILED. Exact uniform cardinality bound for finite adaptive linear reads.
import RangeParityAdaptiveFiber
import RangeParityLinearFiber
import RangeParityAmbiguousGlobal

namespace RangeParityLinear
variable {V : Type*} [AddCommGroup V]
def ambiguous (T : ReadTree V) (target : Form V) (x : V) : Prop :=
  ∃ v : V, (∀ p ∈ T.trace x, p.1 v = 0) ∧ target v = 1
noncomputable def selectShift (target : Form V) (tr : List (Form V × ZMod 2)) : V := by
  classical
  exact if h : ∃ v : V, (∀ p ∈ tr, p.1 v = 0) ∧ target v = 1 then
    Classical.choose h
  else 0

theorem selected_kernel (target : Form V) (tr : List (Form V × ZMod 2)) :
    ∀ p ∈ tr, p.1 (selectShift target tr) = 0 := by
  classical
  intro p hp
  unfold selectShift
  split
  · next h => exact (Classical.choose_spec h).1 p hp
  · simp

theorem selected_flip (T : ReadTree V) (target : Form V) (x : V)
    (h : ambiguous T target x) :
    target (selectShift target (T.trace x)) = 1 := by
  classical
  unfold selectShift
  unfold ambiguous at h
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2

theorem uniform_ambiguous_bound [Fintype V]
    (T : ReadTree V) (target : Form V)
    [DecidablePred (ambiguous T target)] :
    (Finset.univ.filter (ambiguous T target)).card ≤
      2 * (Finset.univ.filter (fun x : V => target x ≠ T.run x)).card := by
  let v : V → V := fun x => selectShift target (T.trace x)
  have plus (x : V) : T.trace (x+v x) = T.trace x ∧ T.run (x+v x) = T.run x :=
    T.shift_same x (v x) (selected_kernel target (T.trace x))
  have minus (x : V) : T.trace (x-v x) = T.trace x := by
    rw [sub_eq_add_neg]
    apply (T.shift_same x (-(v x)) ?_).1
    intro p hp
    rw [map_neg, selected_kernel target (T.trace x) p hp, neg_zero]
  let e : V ≃ V :=
    { toFun := fun x => x + v x
      invFun := fun x => x - v x
      left_inv := by
        intro x
        change x+v x-v (x+v x) = x
        have hv : v (x+v x) = v x := by
          change selectShift target (T.trace (x+v x)) = selectShift target (T.trace x)
          rw [(plus x).1]
        rw [hv, add_sub_cancel_right]
      right_inv := by
        intro x
        change x-v x+v (x-v x) = x
        have hv : v (x-v x) = v x := by
          change selectShift target (T.trace (x-v x)) = selectShift target (T.trace x)
          rw [minus x]
        rw [hv, sub_add_cancel] }
  apply global_ambiguous_bound (ambiguous T target)
    (fun x => target x = T.run x) e
  · intro x
    change ambiguous T target (x+v x) ↔ ambiguous T target x
    simp only [ambiguous, (plus x).1]
  · intro x hx
    change target (x+v x) = T.run (x+v x) ↔ target x ≠ T.run x
    rw [map_add, (plus x).2]
    have hv : target (v x) = 1 := selected_flip T target x hx
    rw [hv, bit_toggle]
end RangeParityLinear