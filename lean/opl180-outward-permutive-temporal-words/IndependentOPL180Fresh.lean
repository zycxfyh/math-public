/- STATIC independent literal original symmetric-radius consumer.
   It uses the standard Mathlib function iterate of a synchronous CA. -/
import OPL180Audit
import Mathlib.Logic.Function.Iterate
namespace IndependentOPL180Fresh
open OPL180 Finset
open scoped BigOperators

def symmetricStep (d : Nat) (f : LocalRule (2*d)) (x : Config) (i : Int) : Bool :=
  f (fun j => x (i+(j.val : Int)-(d : Int)))

theorem exact_run_iterate (d : Nat) (f : LocalRule (2*d)) (t : Nat) (x : Config) :
    run f (d : Int) t x = (symmetricStep d f)^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    funext i
    rw [symmetric_radius_step]
    unfold symmetricStep
    rw [ih]
    rfl

noncomputable def literalTrace {n : Nat} (d : Nat) (f : LocalRule (2*d))
    (i : Int) (start : Nat) (base : Config) (bits : Fin n → Bool) : Fin n → Bool :=
  fun j => ((symmetricStep d f)^[start+j.val]
    (fill base (pivot i (d : Int) start) bits)) i

theorem literal_trace_eq {n : Nat} (d : Nat) (f : LocalRule (2*d))
    (i : Int) (start : Nat) (base : Config) :
    literalTrace (n:=n) d f i start base = temporalTrace f i (d : Int) start base := by
  funext bits j
  unfold literalTrace temporalTrace
  rw [exact_run_iterate]

theorem literal_unique {n : Nat} (d : Nat) (hd : 0 < d)
    (f : LocalRule (2*d)) (hf : RightPermutive f)
    (i : Int) (start : Nat) (base : Config) (target : Fin n → Bool) :
    ∃! bits : Fin n → Bool, literalTrace d f i start base bits = target := by
  rw [literal_trace_eq]
  exact temporal_trace_unique f hf i (d : Int) start base (by omega) target

/-- The exponent bound for the actual original symmetric-radius time
    trace and the explicit finite product sum over all pivot assignments. -/
theorem literal_finite_mass {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : Nat} (d : Nat) (hd : 0 < d)
    (f : LocalRule (2*d)) (hf : RightPermutive f)
    (i : Int) (start : Nat) (base : Config) (p : R)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (target : Fin n → Bool) :
    (min p (1-p))^n ≤
      ((by classical exact ∑ bits : Fin n → Bool,
        if literalTrace d f i start base bits = target then wordMass p bits else 0) : R) ∧
    ((by classical exact ∑ bits : Fin n → Bool,
      if literalTrace d f i start base bits = target then wordMass p bits else 0) : R) ≤
        (max p (1-p))^n := by
  classical
  rw [literal_trace_eq]
  exact temporal_word_mass_bounds f hf i (d : Int) start base (by omega)
    p hp0 hp1 target

#print axioms OPL180.boundary_shift
#print axioms OPL180.boundary_last
#print axioms OPL180.run_upper
#print axioms OPL180.run_extreme
#print axioms OPL180.rightCopy_permutive
#print axioms OPL180.run_rightCopy
#print axioms OPL180.pivot_strict
#print axioms OPL180.fill_at
#print axioms OPL180.fill_outside
#print axioms OPL180.fill_agree_below
#print axioms OPL180.temporal_trace_injective
#print axioms OPL180.temporal_trace_bijective
#print axioms OPL180.temporal_trace_unique
#print axioms OPL180.temporal_trace_rightCopy
#print axioms OPL180.trace_mass_exact
#print axioms OPL180.bit_mass_nonneg
#print axioms OPL180.min_le_bit_mass
#print axioms OPL180.bit_mass_le_max
#print axioms OPL180.word_mass_bounds
#print axioms OPL180.temporal_word_mass_bounds
#print axioms OPL180.max_bias_lt_one
#print axioms OPL180.symmetric_radius_step
#print axioms OPL180.right_shift_control
#print axioms OPL180.constant_false_control
#print axioms OPL180.constant_false_not_permutive
#print axioms OPL180.stationary_trace_same
#print axioms OPL180.stationary_trace_not_surjective
#print axioms exact_run_iterate
#print axioms literal_trace_eq
#print axioms literal_unique
#print axioms literal_finite_mass
end IndependentOPL180Fresh
