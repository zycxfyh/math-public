import Controls
namespace PositiveQuadratic
open MvPolynomial
noncomputable def signedIterates : ℕ → MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ
  | 0 => (X 0, X 1)
  | k+1 => let p := signedIterates k
           (p.1 + (p.1-p.2)^2, p.2 + (p.1-p.2)^2)
theorem signed_iterate_formula (k : ℕ) :
    signedIterates k = (X 0+(k : MvPolynomial (Fin 2) ℚ)*(X 0-X 1)^2,
                        X 1+(k : MvPolynomial (Fin 2) ℚ)*(X 0-X 1)^2) := by
  induction k with
  | zero => simp [signedIterates]
  | succ k ih =>
    rw [signedIterates,ih,Nat.cast_succ]
    exact signed_shear_step _ _ _
theorem signed_shear_degree_bound (k : ℕ) :
    (signedIterates k).1.totalDegree ≤ 2 ∧ (signedIterates k).2.totalDegree ≤ 2 := by
  rw [signed_iterate_formula]
  have hxy : ((X 0 : MvPolynomial (Fin 2) ℚ)-X 1).totalDegree ≤ 1 := by
    calc
      _ ≤ max (X 0 : MvPolynomial (Fin 2) ℚ).totalDegree (X 1 : MvPolynomial (Fin 2) ℚ).totalDegree :=
        totalDegree_sub _ _
      _ = 1 := by simp
  have hp : (((k : MvPolynomial (Fin 2) ℚ))*(X 0-X 1)^2).totalDegree ≤ 2 := by
    apply (totalDegree_mul _ _).trans
    have hcast : (k : MvPolynomial (Fin 2) ℚ) = C (k : ℚ) := by simp
    rw [hcast,totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans (by omega)
  constructor <;> apply (totalDegree_add _ _).trans <;> simp [hp]
#print axioms signed_iterate_formula
#print axioms signed_shear_degree_bound
end PositiveQuadratic

