import IARCerny13SimpleCheck0
import IARCerny13SimpleCheck1
import IARCerny13SimpleCheck2
import IARCerny13SimpleCheck3

namespace IARCerny13Simple
theorem all_local (d : Q) (hd : d≠0) : Local d := by
  fin_cases d
  · exact False.elim (hd rfl)
  · exact local_1
  · exact local_2
  · exact local_3
  · exact local_4
  · exact local_5
  · exact local_6
  · exact local_7
  · exact local_8
  · exact local_9
  · exact local_10
  · exact local_11
  · exact local_12

-- All displacements of the unique nonfixed point, arbitrary reset target.
theorem exact_reset_threshold (d : Q) (hd : d≠0) :
    (∃ w : List Bool, Reset d w ∧ w.length=12+11*(13-d.val)) ∧
    (∀ w : List Bool, Reset d w → 12+11*(13-d.val) ≤ w.length) :=
  exact_of_local (all_local d hd)

theorem cerny13_subclass_bound (d : Q) (h : ∃ w : List Bool, Reset d w) :
    ∃ w : List Bool, Reset d w ∧ w.length ≤ 144 := by
  have hd : d≠0 := by
    intro e
    subst d
    obtain ⟨w,hw⟩ := h
    exact zero_not_reset w hw
  obtain ⟨w,hw,hlen⟩ := (exact_reset_threshold d hd).1
  have hdv : 0 < d.val := ZMod.val_pos.mpr hd
  exact ⟨w,hw,by omega⟩

theorem two_endpoints : formula 1=144 ∧ formula 12=23 := by decide +kernel
theorem shortened_real_control :
    (upperWord 12).dropLast.length=22 ∧
    eval 12 (upperWord 12).dropLast 0=0 ∧
    eval 12 (upperWord 12).dropLast 1=12 := by decide +kernel

#print axioms back_valid
#print axioms back_dom
#print axioms back_pot
#print axioms lower_of_local
#print axioms exact_of_local
#print axioms zero_not_reset
#print axioms local_1
#print axioms local_2
#print axioms local_3
#print axioms local_4
#print axioms local_5
#print axioms local_6
#print axioms local_7
#print axioms local_8
#print axioms local_9
#print axioms local_10
#print axioms local_11
#print axioms local_12
#print axioms all_local
#print axioms exact_reset_threshold
#print axioms cerny13_subclass_bound
#print axioms two_endpoints
#print axioms shortened_real_control
end IARCerny13Simple
