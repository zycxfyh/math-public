/-
A rank-one degree-zero module of a quadratic tensor quotient cannot
contain any nonzero length-one summand. This lemma uses the literal
length projections; no field-dimension computation or positivity
assumption is used to infer the absence of degree-zero letters.
-/
module
public import P032StrictProjection

@[expose] public section
namespace P032Taylor

variable {R E D : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup D] [Module R D]

theorem scalar_split_surjective (e : E ≃ₗ[R] R) (s : R →ₗ[R] E)
    (p : E →ₗ[R] R) (h : ∀ r, p (s r)=r) : Function.Surjective s := by
  intro y
  have hs (r : R) : s r = r • s 1 := by
    rw [← map_smul]; simp [smul_eq_mul]
  have hy : y = e y • e.symm 1 := by
    apply e.injective
    rw [map_smul,LinearEquiv.apply_symm_apply]
    simp [smul_eq_mul]
  have hp (z : E) : p z = e z * p (e.symm 1) := by
    conv_lhs =>
      rw [show z = e z • e.symm 1 by
        apply e.injective
        rw [map_smul,LinearEquiv.apply_symm_apply]
        simp [smul_eq_mul]]
    rw [map_smul,smul_eq_mul]
  have hp1 : e (s 1) * p (e.symm 1)=1 := (hp (s 1)).symm.trans (h 1)
  refine ⟨p y,e.injective ?_⟩
  rw [hs,map_smul,smul_eq_mul,hp]
  calc
    (e y * p (e.symm 1)) * e (s 1) = e y * (e (s 1) * p (e.symm 1)) := by ac_rfl
    _ = e y := by rw [hp1,mul_one]

theorem rank_one_no_letter (e : E ≃ₗ[R] R) (s : R →ₗ[R] E)
    (p : E →ₗ[R] R) (h : ∀ r, p (s r)=r)
    (inc : D →ₗ[R] E) (proj : E →ₗ[R] D)
    (vanish : ∀ r, proj (s r)=0) (leftInv : ∀ d, proj (inc d)=d) :
    ∀ d : D,d=0 := by
  intro d
  obtain ⟨r,hr⟩ := scalar_split_surjective e s p h (inc d)
  exact (leftInv d).symm.trans ((congrArg proj hr.symm).trans (vanish r))

end P032Taylor
