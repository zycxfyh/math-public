import P037OrbitOriginal
import Mathlib.Data.ZMod.Basic
namespace P037Orbit
variable {K : Type*} [CommRing K]
def orbit (x : FState K) : ℕ → FState K
  | 0 => x
  | n+1 => originalF (orbit x n)
theorem orbit_add (x : FState K) (m n : ℕ) :
    orbit x (m+n)=orbit (orbit x m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change originalF (orbit x (m+n)) = originalF (orbit (orbit x m) n)
    rw [ih]
theorem orbit_zero (n : ℕ) : orbit (zeroState : FState K) n=zeroState := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit,ih]; ext <;> simp [originalF,zeroState]
theorem orbit_cycle_nonzero (x : FState K) (hx : x≠zeroState)
    (d : ℕ) (hd : 0<d) (hr : orbit x d=x) :
    ∀ n, orbit x n≠zeroState := by
  have hrep : ∀ m, orbit x (d*m)=x := by
    intro m
    induction m with
    | zero => simp [orbit]
    | succ m ih => rw [Nat.mul_succ,orbit_add,ih,hr]
  intro n hn
  have hle : n≤d*n := by
    have h := Nat.mul_le_mul_right n (show 1≤d by omega)
    simpa using h
  have h := hrep n
  rw [← Nat.add_sub_of_le hle,orbit_add,hn,orbit_zero] at h
  exact hx h.symm

/-- Exact original F over F7: a concrete nonzero 24-step cycle. -/
theorem f7_nonterminating :
    ∀ n, orbit (liftInitial (1 : ZMod 7) 2) n ≠ zeroState := by
  exact orbit_cycle_nonzero _ (by decide +kernel) 24 (by decide)
    (by decide +kernel)

/-- Exact exceptional controls, not a classification of entire F_p space. -/
theorem f3_first_zero_five :
    orbit (liftInitial (1 : ZMod 3) 1) 5=zeroState ∧
    orbit (liftInitial (1 : ZMod 3) 1) 4≠zeroState := by decide +kernel
theorem f5_first_zero_seven :
    orbit (liftInitial (1 : ZMod 5) 2) 7=zeroState ∧
    orbit (liftInitial (1 : ZMod 5) 2) 6≠zeroState := by decide +kernel
theorem f17_first_zero_fifteen :
    orbit (liftInitial (1 : ZMod 17) 3) 15=zeroState ∧
    orbit (liftInitial (1 : ZMod 17) 3) 14≠zeroState := by decide +kernel
end P037Orbit

