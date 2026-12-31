import IARCerny13SimpleTerminal
namespace IARCerny13SimpleFresh
open IARCerny13Simple

theorem exact_subclass_expanded (d : ZMod 13) (hd : d ≠ 0) :
    (∃ w : List Bool, (∃ t : ZMod 13, ∀ q : ZMod 13, eval d w q = t) ∧
      w.length = 12 + 11 * (13 - d.val)) ∧
    (∀ w : List Bool, (∃ t : ZMod 13, ∀ q : ZMod 13, eval d w q = t) →
      12 + 11 * (13 - d.val) ≤ w.length) :=
  exact_reset_threshold d hd

theorem synchronizing_subclass_bound (d : ZMod 13)
    (h : ∃ w : List Bool, ∃ t : ZMod 13, ∀ q : ZMod 13, eval d w q = t) :
    ∃ w : List Bool, (∃ t : ZMod 13, ∀ q : ZMod 13, eval d w q = t) ∧ w.length ≤ 144 :=
  cerny13_subclass_bound d h

theorem nonsync_zero_expanded (w : List Bool) :
    ¬ (∃ t : ZMod 13, ∀ q : ZMod 13, eval 0 w q = t) := zero_not_reset w

theorem exact_endpoint_control : formula 1=144 ∧ formula 12=23 := two_endpoints

theorem truncation_control :
    (upperWord 12).dropLast.length=22 ∧
    eval 12 (upperWord 12).dropLast 0=0 ∧
    eval 12 (upperWord 12).dropLast 1=12 := shortened_real_control

#print axioms exact_subclass_expanded
#print axioms synchronizing_subclass_bound
#print axioms nonsync_zero_expanded
#print axioms exact_endpoint_control
#print axioms truncation_control
#print axioms exact_reset_threshold
#print axioms cerny13_subclass_bound
#print axioms zero_not_reset
#print axioms local_1
#print axioms local_12
end IARCerny13SimpleFresh
