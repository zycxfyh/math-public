import Mathlib.Data.Nat.Basic

namespace P058

/-- Arithmetic of the balanced multipartite universal sufficient cutoff.
    This lemma has no graph or path API. -/
theorem balanced_small_counts (t m p q qi ai : ℕ)
    (ht : 3 ≤ t) (hp : 3*p ≤ t*m)
    (hq : q ≤ p) (hqi : qi ≤ ai) :
    q ≤ t*m - 2*p ∧ qi ≤ t*m - m - 2*p + ai ∧ 2*m+p ≤ t*m+ai := by
  have hm : 3*m ≤ t*m := Nat.mul_le_mul_right m ht
  omega

/-- Even and odd m, including m=2 and m=3. -/
theorem floor_pair_capacity (m : ℕ) (hm : 2 ≤ m) : m ≤ 3*(m/2) := by omega

theorem balanced_capacity (t m : ℕ) (hm : 2 ≤ m) :
    t*m ≤ 3*(t*(m/2)) := by
  calc
    t*m ≤ t*(3*(m/2)) := Nat.mul_le_mul_left t (floor_pair_capacity m hm)
    _ = 3*(t*(m/2)) := by ac_rfl

/-- Above n/3, maximal available same-part pairs necessarily exceed unused vertices.
    The graph construction still has to exhibit min(p,Q) disjoint same-part pairs. -/
theorem balanced_large_counts (t m p : ℕ) (hm : 2 ≤ m)
    (hfeasible : 2*p ≤ t*m) (hp : t*m < 3*p) :
    t*m - 2*p < min p (t*(m/2)) := by
  have hc := balanced_capacity t m hm
  have hp0 : t*m - 2*p < p := by omega
  have hq0 : t*m - 2*p < t*(m/2) := by omega
  omega

theorem bipartite_floor_cutoff (m p : ℕ) :
    p + p/2 ≤ m ↔ 3*p ≤ 2*m+1 := by omega

#print axioms balanced_small_counts
#print axioms floor_pair_capacity
#print axioms balanced_large_counts
#print axioms bipartite_floor_cutoff

end P058
