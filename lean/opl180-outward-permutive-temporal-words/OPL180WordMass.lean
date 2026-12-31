/- STATIC, uncompiled. Exact finite conditional product weights only.
   The infinite Bernoulli product measure and a.s. conclusion are paper-only. -/
import OPL180Trace
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
namespace OPL180
open Finset
open scoped BigOperators

section Weights
variable {R : Type*} [CommRing R]

def bitMass (p : R) : Bool → R
  | false => 1-p
  | true => p

def wordMass {n : Nat} (p : R) (bits : Fin n → Bool) : R :=
  ∏ j : Fin n, bitMass p (bits j)

/-- Sum over all actual pivot assignments, after fixing the complement.
    This is a finite product-weight expression, not an assumed probability law. -/
noncomputable def traceMass {w n : Nat} (f : LocalRule w)
    (i r : Int) (start : Nat) (base : Config) (p : R)
    (target : Fin n → Bool) : R := by
  classical
  exact ∑ bits : Fin n → Bool,
    if temporalTrace f i r start base bits = target then wordMass p bits else 0

theorem trace_mass_exact {w n : Nat} (f : LocalRule w)
    (hf : RightPermutive f) (i r : Int) (start : Nat) (base : Config)
    (hr : 0 < r) (p : R) (target : Fin n → Bool) :
    ∃ bits : Fin n → Bool,
      temporalTrace f i r start base bits = target ∧
      (∀ v : Fin n → Bool, temporalTrace f i r start base v = target → v = bits) ∧
      traceMass f i r start base p target = wordMass p bits := by
  classical
  obtain ⟨bits,hbits,huniq⟩ := temporal_trace_unique f hf i r start base hr target
  refine ⟨bits,hbits,huniq,?_⟩
  unfold traceMass
  rw [Finset.sum_eq_single_of_mem bits (Finset.mem_univ bits)]
  · simp [hbits]
  · intro v _ hv
    have hno : temporalTrace f i r start base v ≠ target := by
      intro h
      exact hv (huniq v h)
    simp [hno]

end Weights

section Ordered
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem bit_mass_nonneg (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bitMass p b := by
  cases b
  · exact sub_nonneg.mpr hp1
  · exact hp0

theorem min_le_bit_mass (p : R) (b : Bool) :
    min p (1-p) ≤ bitMass p b := by
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem bit_mass_le_max (p : R) (b : Bool) :
    bitMass p b ≤ max p (1-p) := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem word_mass_bounds {n : Nat} (p : R) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (bits : Fin n → Bool) :
    (min p (1-p))^n ≤ wordMass p bits ∧
    wordMass p bits ≤ (max p (1-p))^n := by
  have hmin : 0 ≤ min p (1-p) := le_min hp0 (sub_nonneg.mpr hp1)
  have hl : (∏ _ : Fin n, min p (1-p)) ≤
      ∏ j : Fin n, bitMass p (bits j) :=
    Finset.prod_le_prod₀ (fun _ _ => hmin)
      (fun j _ => min_le_bit_mass p (bits j))
  have hu : (∏ j : Fin n, bitMass p (bits j)) ≤
      ∏ _ : Fin n, max p (1-p) :=
    Finset.prod_le_prod₀ (fun j _ => bit_mass_nonneg p hp0 hp1 (bits j))
      (fun j _ => bit_mass_le_max p (bits j))
  constructor
  · simpa [wordMass,Finset.prod_const,Finset.card_fin] using hl
  · simpa [wordMass,Finset.prod_const,Finset.card_fin] using hu

/-- Exact finite temporal-word bounds in any linearly strictly ordered
    commutative ring, including rational and real coefficients. -/
theorem temporal_word_mass_bounds {w n : Nat} (f : LocalRule w)
    (hf : RightPermutive f) (i r : Int) (start : Nat) (base : Config)
    (hr : 0 < r) (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (target : Fin n → Bool) :
    (min p (1-p))^n ≤ traceMass f i r start base p target ∧
    traceMass f i r start base p target ≤ (max p (1-p))^n := by
  obtain ⟨bits,_,_,he⟩ := trace_mass_exact f hf i r start base hr p target
  rw [he]
  exact word_mass_bounds p hp0 hp1 bits

theorem max_bias_lt_one (p : R) (hp0 : 0 < p) (hp1 : p < 1) :
    max p (1-p) < 1 := by
  rcases le_total p (1-p) with h|h
  · rw [max_eq_right h]
    exact sub_lt_self 1 hp0
  · rw [max_eq_left h]
    exact hp1

end Ordered
end OPL180
