/-
Finite projections of an actual minimal resolution and its binary
A-infinity operations. No general A-infinity implementation is needed
for the contradiction: exactness/minimality and the arity-two
Stasheff identity on the indicated homogeneous degrees suffice.
-/
module
public import P032StrictTerminal

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct

variable {R A B C D : Type} [CommRing R] [IsLocalRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- Exactness in degrees one, two and three and minimal incoming
differentials are literal properties of the competing resolution.
The fourth module can be zero; no projective dimension is assumed. -/
structure MinimalPrefix (f : A →ₗ[R] R) (g : B →ₗ[R] A)
    (h : C →ₗ[R] B) (i : D →ₗ[R] C) : Prop where
  exact₁ : ∀ a, f a=0 ↔ ∃ b, g b=a
  exact₂ : ∀ b, g b=0 ↔ ∃ c, h c=b
  exact₃ : ∀ c, h c=0 ↔ ∃ d, i d=c
  minimal₂ : ∀ b, g b ∈ maximalIdeal R • (⊤ : Submodule R A)
  minimal₃ : ∀ c, h c ∈ maximalIdeal R • (⊤ : Submodule R B)
  minimal₄ : ∀ d, i d ∈ maximalIdeal R • (⊤ : Submodule R C)

def MinimalPrefix.beginning {f : A →ₗ[R] R} {g : B →ₗ[R] A}
    {h : C →ₗ[R] B} {i : D →ₗ[R] C} (p : MinimalPrefix f g h i) :
    Beginning R A B C where
  f := f
  g := g
  h := h
  exact₁ := p.exact₁
  exact₂ := p.exact₂
  min₁ a ha := by
    obtain ⟨b,rfl⟩ := (p.exact₁ a).mp ha
    exact p.minimal₂ b
  min₂ b hb := by
    obtain ⟨c,rfl⟩ := (p.exact₂ b).mp hb
    exact p.minimal₃ c
  min₃ c hc := by
    obtain ⟨d,rfl⟩ := (p.exact₃ c).mp hc
    exact p.minimal₄ d

variable {s : Beginning R A B C}

/-- Restrict m₂ itself (not a choice of auxiliary left/right operators)
to the relevant homogeneous degree pairs. The equations are the exact
m₁/m₂ Stasheff identity d(ab)=d(a)b+(-1)^|a|a d(b), where d vanishes
on the degree-zero summand R. -/
structure ArityTwoData (s : Beginning R A B C) where
  m₀₀ : R →ₗ[R] R →ₗ[R] R
  m₀₁ : R →ₗ[R] A →ₗ[R] A
  m₁₀ : A →ₗ[R] R →ₗ[R] A
  m₀₂ : R →ₗ[R] B →ₗ[R] B
  m₂₀ : B →ₗ[R] R →ₗ[R] B
  m₁₁ : A →ₗ[R] A →ₗ[R] B
  m₁₂ : A →ₗ[R] B →ₗ[R] C
  m₂₁ : B →ₗ[R] A →ₗ[R] C
  rule₀₁ : ∀ r a,s.f (m₀₁ r a)=m₀₀ r (s.f a)
  rule₁₀ : ∀ a r,s.f (m₁₀ a r)=m₀₀ (s.f a) r
  rule₀₂ : ∀ r b,s.g (m₀₂ r b)=m₀₁ r (s.g b)
  rule₂₀ : ∀ b r,s.g (m₂₀ b r)=m₁₀ (s.g b) r
  rule₁₁ : ∀ a a',s.g (m₁₁ a a')=m₀₁ (s.f a) a'-m₁₀ a (s.f a')
  rule₁₂ : ∀ a b,s.h (m₁₂ a b)=m₀₂ (s.f a) b-m₁₁ a (s.g b)
  rule₂₁ : ∀ b a,s.h (m₂₁ b a)=m₁₁ (s.g b) a+m₂₀ b (s.f a)

theorem linear_from_scalar {M : Type} [AddCommGroup M] [Module R M]
    (l : R →ₗ[R] M) (r : R) : l r=r • l 1 := by
  conv_lhs => rw [show r=r • (1:R) by simp [smul_eq_mul]]
  rw [map_smul]

theorem first_scalar {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (l : R →ₗ[R] M →ₗ[R] N) (r : R) (v : M) :
    l r v=r • l 1 v := by
  rw [linear_from_scalar,LinearMap.smul_apply]

/-- Build the exact old binary fragment by evaluating the degree-zero
binary arguments at the scalar unit. No unitality over R is assumed. -/
def ArityTwoData.fragment (m : ArityTwoData s) : BinaryFragment s where
  p := m.m₀₀ 1 1
  L := m.m₀₁ 1
  J := m.m₁₀.flip 1
  L₂ := m.m₀₂ 1
  J₂ := m.m₂₀.flip 1
  pair := m.m₁₁
  mix := m.m₁₂
  rev := m.m₂₁
  left₁ a := by
    rw [m.rule₀₁,linear_from_scalar,smul_eq_mul,mul_comm]
  right₁ a := by
    change s.f (m.m₁₀ a 1)=_
    rw [m.rule₁₀,first_scalar,smul_eq_mul,mul_comm]
  left₂ b := m.rule₀₂ 1 b
  right₂ b := m.rule₂₀ b 1
  rule₁₁ a a' := by
    change s.g (m.m₁₁ a a')=s.f a • m.m₀₁ 1 a'-s.f a' • m.m₁₀ a 1
    rw [m.rule₁₁,first_scalar m.m₀₁,linear_from_scalar (m.m₁₀ a)]
  rule₁₂ a b := by rw [m.rule₁₂,first_scalar]
  rule₂₁ b a := by
    change s.h (m.m₂₁ b a)=m.m₁₁ (s.g b) a+s.f a • m.m₂₀ b 1
    rw [m.rule₂₁,linear_from_scalar]

variable {Q : Type} [Ring Q] [Algebra R Q]
variable (h : ℕ → Submodule R Q) [GradedAlgebra h]

/-- The actual residue-field equality of m₂ and quotient
multiplication, evaluated on the needed degree pairs, produces the
BinaryFibre data without choosing alternative binary operations. -/
theorem ArityTwoData.fibre (m : ArityTwoData s)
    (e₁ : h 1 ≃ₗ[R] A) (e₂ : h 2 ≃ₗ[R] B) (e₃ : h 3 ≃ₗ[R] C)
    (unit : (1 : ResidueField R) ⊗ₜ[R] m.m₀₀ 1 1=(1 : ResidueField R) ⊗ₜ[R] (1:R))
    (pair : ∀ a a' : A, (1 : ResidueField R) ⊗ₜ[R] m.m₁₁ a a' =
      (1 : ResidueField R) ⊗ₜ[R] e₂ (gradedMul h (e₁.symm a) (e₁.symm a')))
    (mix : ∀ a : A, ∀ b : B, (1 : ResidueField R) ⊗ₜ[R] m.m₁₂ a b =
      (1 : ResidueField R) ⊗ₜ[R] e₃ (gradedMul h (e₁.symm a) (e₂.symm b)))
    (rev : ∀ b : B, ∀ a : A, (1 : ResidueField R) ⊗ₜ[R] m.m₂₁ b a =
      (1 : ResidueField R) ⊗ₜ[R] e₃ (gradedMul h (e₂.symm b) (e₁.symm a))) :
    BinaryFibre h m.fragment e₁ e₂ e₃ :=
  ⟨unit,pair,mix,rev⟩

end P032Taylor
