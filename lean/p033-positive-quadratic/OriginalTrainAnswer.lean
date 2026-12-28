import OriginalTrainEquivalence
import SignedControl
namespace PositiveQuadratic
open MvPolynomial
universe u

/-- Paper Definition (PLT) is the normalized weight-one identity. For this
    nonnegative quadratic class the graph criterion answers Q9.3. -/
theorem original_9_3_nonnegative {ι : Type u} [Fintype ι] [DecidableEq ι]
    (F : System (ι := ι) ℚ≥0)
    (h : ∃ m : ℕ, 0<m ∧ ∃ c : ℕ → ℚ, F.PlenaryMonic m c) :
    ∀ k i, (F.rational.coordinates k i).totalDegree ≤ 2^(Fintype.card ι-1) :=
  F.monic_train_sharp_degree_bound h

/-- The explicit sharp example has minimal top principal power n+1.
    In original positive indexing its rank is r=n+1, and its dimension
    is n+1 (weight coordinate plus n weight-zero coordinates). -/
theorem sharp_with_exact_principal_rank (n : ℕ) (hn : 0<n) :
    (∃ c, PrincipalMonic n n c) ∧
    (∀ m c, PrincipalMonic n m c → n+1≤m+1) ∧
    (∀ k i, ((chainSystem n).rational.coordinates k i).totalDegree ≤ 2^((n+1)-2)) ∧
    (∃ k i, ((chainSystem n).rational.coordinates k i).totalDegree = 2^((n+1)-2)) := by
  have hp := chain_principal_rank_exact n hn
  have hd := chain_bound_and_sharp n hn
  refine ⟨hp.1,?_,?_,?_⟩
  · intro m c h; exact Nat.succ_le_succ (hp.2 m c h)
  · simpa only [show n+1-2=n-1 by omega] using hd.1
  · simpa only [show n+1-2=n-1 by omega] using hd.2

theorem square_no_monic_train :
    ¬ ∃ m : ℕ, 0<m ∧ ∃ c : ℕ → ℚ, squareSystem.PlenaryMonic m c := by
  intro h
  exact square_cycle (squareSystem.monic_train_iff_noQuadraticCycle.mp h)
#print axioms original_9_3_nonnegative
#print axioms sharp_with_exact_principal_rank
#print axioms square_no_monic_train
end PositiveQuadratic

