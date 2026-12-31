import OPL180WordMass
namespace OPL180

/-- Exact symmetric-radius specialization to the primary Taati model. -/
theorem symmetric_radius_step (d : Nat) (f : LocalRule (2*d))
    (t : Nat) (x : Config) (i : Int) :
    run f (d : Int) (t+1) x i =
      f (fun j => run f (d : Int) t x (i + (j.val : Int) - (d : Int))) := by
  change f (fun j => run f (d : Int) t x (i+offset (d : Int) j)) = _
  apply congrArg f
  funext j
  apply congrArg (run f (d : Int) t x)
  unfold offset
  rw [Nat.cast_mul]
  omega

theorem right_shift_control :
    run (rightCopy 0) 1 1 (fun z => decide (z=1)) 0 = true := by
  decide +kernel

def constantFalse : LocalRule 0 := fun _ => false

theorem constant_false_control : run constantFalse 1 1 (fun _ => true) 0 = false := by
  decide +kernel

theorem constant_false_not_permutive : ¬ RightPermutive constantFalse := by
  intro h
  have he := h (fun _ => false) (fun _ => true)
    (by intro j hj; omega) (by decide +kernel)
  exact he rfl

/-- Merely permutive is not enough: with zero rightward displacement the
    same initial cell supplies both times. No differing two-bit word. -/
theorem stationary_trace_same (bits : Fin 2 → Bool) :
    temporalTrace (rightCopy 0) 0 0 0 (fun _ => false) bits 0 =
    temporalTrace (rightCopy 0) 0 0 0 (fun _ => false) bits 1 := by
  unfold temporalTrace
  rw [run_rightCopy,run_rightCopy]
  simp [boundary]

theorem stationary_trace_not_surjective :
    ¬ Function.Surjective
      (temporalTrace (n:=2) (rightCopy 0) 0 0 0 (fun _ => false)) := by
  intro h
  let target : Fin 2 → Bool := fun j => decide (j.val=1)
  obtain ⟨u,hu⟩ := h target
  have h0 := congrFun hu (0 : Fin 2)
  have h1 := congrFun hu (1 : Fin 2)
  have hbad := h0.symm.trans ((stationary_trace_same u).trans h1)
  change false = true at hbad
  contradiction

#print axioms boundary_shift
#print axioms boundary_last
#print axioms run_upper
#print axioms run_extreme
#print axioms rightCopy_permutive
#print axioms run_rightCopy
#print axioms pivot_strict
#print axioms fill_at
#print axioms fill_outside
#print axioms fill_agree_below
#print axioms temporal_trace_injective
#print axioms temporal_trace_bijective
#print axioms temporal_trace_unique
#print axioms temporal_trace_rightCopy
#print axioms trace_mass_exact
#print axioms bit_mass_nonneg
#print axioms min_le_bit_mass
#print axioms bit_mass_le_max
#print axioms word_mass_bounds
#print axioms temporal_word_mass_bounds
#print axioms max_bias_lt_one
#print axioms symmetric_radius_step
#print axioms right_shift_control
#print axioms constant_false_control
#print axioms constant_false_not_permutive
#print axioms stationary_trace_same
#print axioms stationary_trace_not_surjective
end OPL180
