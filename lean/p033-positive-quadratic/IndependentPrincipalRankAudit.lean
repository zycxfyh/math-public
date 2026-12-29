import PrincipalHomogeneousBridge
import OriginalTrainAnswer

namespace PositiveQuadratic
open MvPolynomial

/-- Exact positive-index principal rank and attainability of the bound
for the verified chain, now with the full homogeneous relation. -/
theorem chain_homogeneous_sharp (n : ℕ) (hn : 0<n) :
    (∃ c, (chainSystem n).PrincipalHomogeneous n c) ∧
    (∀ m c, (chainSystem n).PrincipalHomogeneous m c → n+1≤m+1) ∧
    (∀ k i, ((chainSystem n).rational.coordinates k i).totalDegree ≤
      2^(min (Fintype.card (Fin n)-1) (n-1))) ∧
    (∃ k i, ((chainSystem n).rational.coordinates k i).totalDegree =
      2^(min (Fintype.card (Fin n)-1) (n-1))) := by
  obtain ⟨hc,hmin,hbound,hsharp⟩ := sharp_with_exact_principal_rank n hn
  obtain ⟨c,hr⟩ := hc
  refine ⟨⟨c,(chainSystem n).normalized_implies_homogeneous n c hr⟩,?_,?_,?_⟩
  · intro m c h
    exact hmin m c ((chainSystem n).homogeneous_implies_normalized m c h)
  · exact (chainSystem n).homogeneous_rank_plenary_degree_bound n hn c
      ((chainSystem n).normalized_implies_homogeneous n c hr)
  · simpa [show n+1-2=n-1 by omega] using hsharp

/-- A genuine quadratic self-cycle rules out both identities. -/
theorem square_no_homogeneous_principal :
    ¬ ∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,squareSystem.PrincipalHomogeneous m c := by
  intro h
  exact square_no_monic_train (squareSystem.homogeneous_principal_iff_plenary.mp h)

/-- The homogeneous relation is not just a statement on weight one:
it applies also on the zero-weight fibre. -/
theorem chain_zero_weight_control (n : ℕ) (hn : 0<n) (u : Fin n → ℚ) :
    (chainSystem n).principalAt (0,u) n = 0 := by
  obtain ⟨⟨c,hc⟩,_,_,_⟩ := chain_homogeneous_sharp n hn
  have hh := hc (0,u)
  have hz : (∑ k ∈ Finset.range n,
      (c k*((0,u) : BaricSpace (Fin n)).1^(n-k)) •
        (chainSystem n).principalAt (0,u) k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hnz : n-k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [zero_pow hnz]
  rw [hz,add_zero] at hh
  exact hh

#check System.principal_rank_plenary_degree_bound
#check System.normalized_principal_iff_plenary
#check System.normalized_implies_homogeneous
#check System.homogeneous_principal_iff_plenary
#check System.homogeneous_rank_plenary_degree_bound
#check chain_homogeneous_sharp
#check square_no_homogeneous_principal
#check chain_zero_weight_control

#print axioms Support.principal_bounded_iff_noQuadraticCycle
#print axioms Support.plenary_degrees_rank_bound
#print axioms System.principalPoly_degree
#print axioms System.principal_eq_rational
#print axioms System.normalized_principal_shift
#print axioms System.principal_polynomial_shift
#print axioms System.principal_rank_degrees_le
#print axioms System.principal_rank_plenary_degree_bound
#print axioms System.principal_relation_of_bounded
#print axioms System.principal_monic_iff_noQuadraticCycle
#print axioms System.normalized_principal_iff_plenary
#print axioms System.normalized_implies_homogeneous
#print axioms System.homogeneous_principal_iff_plenary
#print axioms System.homogeneous_rank_plenary_degree_bound
#print axioms chain_homogeneous_sharp
#print axioms square_no_homogeneous_principal
#print axioms chain_zero_weight_control
end PositiveQuadratic
