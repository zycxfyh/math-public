import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! UNCOMPILED. Exact coefficient extraction for the reduced half-root
matrix pencil. The coefficients are endomorphisms, not commuting
indeterminates; only the field scalar parameters commute. -/
namespace RankFiveHalfRoot
variable {K E : Type*} [Field K] [CharZero K]
  [AddCommGroup E] [Module K E]

/-- A cubic vector-valued polynomial that vanishes at all scalars has zero
coefficients. The four evaluations are exact; no matrix enumeration. -/
theorem cubic_vector_coefficients_zero (c₀ c₁ c₂ c₃ : E)
    (h : ∀ a : K,c₀+a • c₁+a^2 • c₂+a^3 • c₃=0) :
    c₀=0 ∧ c₁=0 ∧ c₂=0 ∧ c₃=0 := by
  let f (a : K) := c₀+a • c₁+a^2 • c₂+a^3 • c₃
  have hf (a : K) : f a=0 := h a
  have h₀ : c₀=0 := by simpa [f] using hf 0
  have h₂ : c₂=0 := by
    calc
      c₂ = (1/2:K) • (f 1+f (-1)) := by
        dsimp [f]
        rw [h₀]
        module
      _ = 0 := by rw [hf,hf]; simp
  have h₃ : c₃=0 := by
    calc
      c₃ = (1/6:K) • (f 2-(2:K) • f 1) := by
        dsimp [f]
        rw [h₀,h₂]
        module
      _ = 0 := by rw [hf,hf]; simp
  have h₁ : c₁=0 := by
    simpa [f,h₀,h₂,h₃] using hf 1
  exact ⟨h₀,h₁,h₂,h₃⟩

/-- Also used for the adjacent degree-two and degree-one coefficients. -/
theorem quadratic_vector_coefficients_zero (c₀ c₁ c₂ : E)
    (h : ∀ a : K,c₀+a • c₁+a^2 • c₂=0) :
    c₀=0 ∧ c₁=0 ∧ c₂=0 := by
  obtain ⟨h₀,h₁,h₂,_⟩ := cubic_vector_coefficients_zero (K:=K) c₀ c₁ c₂ 0
    (by intro a; simpa using h a)
  exact ⟨h₀,h₁,h₂⟩

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Exact expansion preserving the order of all matrix/endomorphism
products. No commuting matrix assumption. -/
theorem reduced_pencil_expand (Z P R : Module.End K W) (a b : K) :
    let H := Z+a • P+b • R
    H*H*(P+(2*a) • R)+H*R =
      (Z*Z*P+Z*R + b • ((Z*R+R*Z)*P+R*R) + b^2 • (R*R*P)) +
      a • ((Z*P+P*Z)*P+(2:K) • (Z*Z*R)+P*R +
        b • ((P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)) +
        b^2 • ((2:K) • (R*R*R))) +
      a^2 • (P*P*P+(2:K) • ((Z*P+P*Z)*R) +
        b • ((2:K) • ((P*R+R*P)*R))) +
      a^3 • ((2:K) • (P*P*R)) := by
  dsimp
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_assoc]
  module

/-- All nine actual polynomial identities from the paper, derived from
one universal reduced-pencil identity. Only char0 and field arithmetic. -/
theorem reduced_pencil_coefficients (Z P R : Module.End K W)
    (h : ∀ a b : K, let H:=Z+a • P+b • R
      H*H*(P+(2*a) • R)+H*R=0) :
    Z*Z*P+Z*R=0 ∧
    (Z*P+P*Z)*P+(2:K) • (Z*Z*R)+P*R=0 ∧
    (Z*R+R*Z)*P+R*R=0 ∧
    P*P*P+(2:K) • ((Z*P+P*Z)*R)=0 ∧
    (P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)=0 ∧
    R*R*P=0 ∧ P*P*R=0 ∧
    P*(R*R)+R*P*R=0 ∧ R*R*R=0 := by
  let c₀ (b : K) := Z*Z*P+Z*R+b • ((Z*R+R*Z)*P+R*R)+b^2 • (R*R*P)
  let c₁ (b : K) := (Z*P+P*Z)*P+(2:K) • (Z*Z*R)+P*R +
    b • ((P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)) + b^2 • ((2:K) • (R*R*R))
  let c₂ (b : K) := P*P*P+(2:K) • ((Z*P+P*Z)*R)+
    b • ((2:K) • ((P*R+R*P)*R))
  let c₃ := (2:K) • (P*P*R)
  have hf (b : K) : ∀ a : K,c₀ b+a • c₁ b+a^2 • c₂ b+a^3 • c₃=0 := by
    intro a
    have hh := h a b
    dsimp only at hh
    rw [reduced_pencil_expand] at hh
    exact hh
  have hg (b : K) := cubic_vector_coefficients_zero (K:=K)
    (c₀ b) (c₁ b) (c₂ b) c₃ (hf b)
  obtain ⟨e00,e01,e02⟩ := quadratic_vector_coefficients_zero (K:=K)
    (Z*Z*P+Z*R) ((Z*R+R*Z)*P+R*R) (R*R*P)
    (fun b => (hg b).1)
  obtain ⟨e10,e11,e12⟩ := quadratic_vector_coefficients_zero (K:=K)
    ((Z*P+P*Z)*P+(2:K) • (Z*Z*R)+P*R)
    ((P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)) ((2:K) • (R*R*R))
    (fun b => (hg b).2.1)
  obtain ⟨e20,e21,_⟩ := quadratic_vector_coefficients_zero (K:=K)
    (P*P*P+(2:K) • ((Z*P+P*Z)*R))
    ((2:K) • ((P*R+R*P)*R)) 0
    (fun b => by simpa using (hg b).2.2.1)
  have e30 : (2:K) • (P*P*R)=0 := (hg 0).2.2.2
  have htwo : (2:K)≠0 := by norm_num
  refine ⟨e00,e10,e01,e20,e11,e02,
    (smul_eq_zero.mp e30).resolve_left htwo,?_,
    (smul_eq_zero.mp e12).resolve_left htwo⟩
  have e21' := (smul_eq_zero.mp e21).resolve_left htwo
  simpa [add_mul,mul_assoc] using e21'

/-- Directly consume the original necessary equation and the proved
fourth-power nilpotence of affine pencil members; no additional model. -/
theorem pencil_reduced (Z P R : Module.End K W)
    (h : ∀ a b : K, let H:=Z+a • P+b • R
      (2:K) • H^4+H*H*P+(2*a) • (H*H*R)+H*R=0)
    (hnil : ∀ a b : K,(Z+a • P+b • R)^4=0) :
    ∀ a b : K, let H:=Z+a • P+b • R
      H*H*(P+(2*a) • R)+H*R=0 := by
  intro a b
  dsimp
  have hh := h a b
  dsimp at hh
  rw [hnil,smul_zero,zero_add] at hh
  simpa only [mul_add,mul_smul_comm] using hh

-- #print axioms cubic_vector_coefficients_zero
-- #print axioms reduced_pencil_expand
-- #print axioms reduced_pencil_coefficients
-- #print axioms pencil_reduced
end RankFiveHalfRoot
