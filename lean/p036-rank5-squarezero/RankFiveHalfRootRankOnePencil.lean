import RankFiveHalfRootRZero
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! UNCOMPILED. New rank-one pencil lemma, avoiding trace restriction and
even polynomial differentiation: a nonzero resolvent vector would give
a nonzero eigenvalue of a nilpotent pencil member. Four exact scalar
evaluations recover the necessary moments. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem rank_one_pencil_moments (Z : Module.End K W) (p : W) (hp : p≠0)
    (ψ : W→ₗ[K] K) (hZ : Z^4=0)
    (hnil : ∀ t : K,(Z+t • ψ.smulRight p)^4=0) :
    ψ p=0 ∧ ψ (Z p)=0 ∧ ψ (Z (Z p))=0 ∧ ψ (Z (Z (Z p)))=0 := by
  let q (a : K) : W := a^3 • p+a^2 • Z p+a • Z (Z p)+Z (Z (Z p))
  have hz : Z (Z (Z (Z p)))=0 := by
    have h := congrArg (fun f : Module.End K W=>f p) hZ
    simpa [pow_succ,mul_apply_eq_comp] using h
  have hres (a : K) : Z (q a)+a^4 • p=a • q a := by
    simp only [q,map_add,map_smul,hz,add_zero,smul_add,smul_smul]
    module
  have hq (a : K) (ha : a≠0) : q a≠0 := by
    intro h
    have hh := hres a
    rw [h,map_zero,smul_zero,zero_add] at hh
    exact hp ((smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ ha))
  have hzero (a : K) (ha : a≠0) : ψ (q a)=0 := by
    by_contra hne
    let t := a^4/(ψ (q a))
    have ht : t * ψ (q a)=a^4 := by dsimp [t]; exact div_mul_cancel₀ _ hne
    let H : Module.End K W := Z+t • ψ.smulRight p
    have hH : H^4=0 := hnil t
    have he : H (q a)=a • q a := by
      change Z (q a)+ t • (ψ (q a) • p)=a • q a
      rw [smul_smul,ht]
      exact hres a
    have hh := kills_of_smul H hH (hq a ha) he
    rw [he] at hh
    exact hq a ha ((smul_eq_zero.mp hh).resolve_left ha)
  have e1 := hzero 1 (by norm_num)
  have e2 := hzero 2 (by norm_num)
  have e3 := hzero 3 (by norm_num)
  have e4 := hzero 4 (by norm_num)
  simp only [q,map_add,map_smul,smul_eq_mul] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (1/6:K)*(-e1+3*e2-3*e3+e4)
  · linear_combination (1/6:K)*(9*e1-24*e2+21*e3-6*e4)
  · linear_combination (1/6:K)*(-26*e1+57*e2-42*e3+11*e4)
  · linear_combination (1/6:K)*(24*e1-36*e2+24*e3-6*e4)

theorem rank_one_pencil_trace_moments (Z P : Module.End K W)
    (hZ : Z^4=0) (hP : imageRank P=1)
    (hnil : ∀ t : K,(Z+t • P)^4=0) :
    ∀ k<4,LinearMap.trace K W (Z^k*P)=0 := by
  obtain ⟨p,hp,ψ,hψ⟩ := rank_one_factor P hP
  have hnil' : ∀ t : K,(Z+t • ψ.smulRight p)^4=0 := by
    intro t
    rw [←hψ]
    exact hnil t
  obtain ⟨h0,h1,h2,h3⟩ := rank_one_pencil_moments Z p hp ψ hZ hnil'
  intro k hk
  rw [rank_one_trace_moment Z P p ψ hψ]
  have hh : k=0∨k=1∨k=2∨k=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · simpa using h0
  · simpa using h1
  · simpa [pow_succ,mul_apply_eq_comp] using h2
  · simpa [pow_succ,mul_apply_eq_comp] using h3

theorem rank_one_pencil_common_kernel (Z P : Module.End K W)
    (hZ : Z^4=0) (hP : imageRank P=1)
    (hnil : ∀ t : K,(Z+t • P)^4=0) :
    ∃ v : W,v≠0 ∧ Z v=0 ∧ P v=0 :=
  common_kernel_rank_one Z P hZ hP (rank_one_pencil_trace_moments Z P hZ hP hnil)

theorem common_kernel_R_zero_of_pencil (Z P : Module.End K W)
    (hd0 : 0<Module.finrank K W) (hd : Module.finrank K W≤4)
    (hZ : Z^4=0) (hP : P^3=0)
    (hrel : Z*P*P+P*Z*P=0)
    (hnil : ∀ t : K,(Z+t • P)^4=0) :
    ∃ v : W,v≠0 ∧ Z v=0 ∧ P v=0 :=
  common_kernel_R_zero Z P hd0 hd hZ hP hrel
    (fun hP1=>rank_one_pencil_trace_moments Z P hZ hP1 hnil)

-- #print axioms rank_one_pencil_moments
-- #print axioms rank_one_pencil_common_kernel
-- #print axioms common_kernel_R_zero_of_pencil
end RankFiveHalfRoot
