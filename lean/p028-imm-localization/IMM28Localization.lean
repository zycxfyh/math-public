/- P028 original-context conclusion, uncompiled candidate.
   Native IsLocalization and IsLocalizedModule precisely characterize the
   actual ring/module of fractions. The localized module is k×k, whose
   projection image is not an ideal multiple. -/
import IMM28Scalar
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise

set_option autoImplicit false
open scoped Pointwise
namespace IMM28
noncomputable section
variable (k : Type) [Field k]

/-- The original paper's IMM condition, using the actual native endomorphism
    range and product of an ideal with the whole module. -/
def IsIMM (R0 M0 : Type) [CommRing R0] [AddCommGroup M0] [Module R0 M0] : Prop :=
  ∀ f : M0 →ₗ[R0] M0, ∃ I : Ideal R0,
    LinearMap.range f = I • (⊤ : Submodule R0 M0)

theorem M_isIMM : IsIMM (R k) (M k) := by
  intro f
  obtain ⟨r,hr⟩ := all_endomorphisms_scalar k f
  refine ⟨Ideal.span {r},?_⟩
  rw [Submodule.ideal_span_singleton_smul]
  ext m
  rw [Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_range]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,Submodule.mem_top, (hr x).symm.trans hx⟩
  · rintro ⟨x,_,hx⟩
    exact ⟨x,(hr x).trans hx⟩

/-- Coordinate tail map is R-linear via the explicit tail algebra on k. -/
def tailVec : V k →ₗ[R k] (k × k) where
  toFun z := (tail k z.1,tail k z.2)
  map_add' x y := by ext <;> simp
  map_smul' r z := by
    change (tail k (r*z.1),tail k (r*z.2))=
      (tail k r*tail k z.1,tail k r*tail k z.2)
    simp

theorem K_le_tailKer : K k≤LinearMap.ker (tailVec k) := by
  intro z hz
  obtain ⟨hx,hy⟩ := K_tail_zero k z hz
  change (tail k z.1,tail k z.2)=(0,0)
  simp [hx,hy]

def tailQuot : M k →ₗ[R k] (k × k) := (K k).liftQ (tailVec k) (K_le_tailKer k)

@[simp] theorem tailQuot_q (z : V k) : tailQuot k (q k z)=(tail k z.1,tail k z.2) :=
  rfl

theorem tailQuot_surj : Function.Surjective (tailQuot k) := by
  intro z
  exact ⟨q k (constant k z.1,constant k z.2),by rw [tailQuot_q,tail_constant,tail_constant]⟩

/-- Equal tail vectors differ only on finitely many coordinates. An actual
    cofinite scalar mask in the multiplicative set kills the difference. -/
theorem same_tailVec_mask (x y : V k) (h : tailVec k x=tailVec k y) :
    ∃ c : denom k, c.val • x=c.val • y := by
  have h1 : tail k x.1=tail k y.1 := congrArg Prod.fst h
  have h2 : tail k x.2=tail k y.2 := congrArg Prod.snd h
  obtain ⟨N,hN⟩ := tail_spec k x.1
  obtain ⟨M,hM⟩ := tail_spec k y.1
  obtain ⟨P,hP⟩ := tail_spec k x.2
  obtain ⟨Q,hQ⟩ := tail_spec k y.2
  let B := N+M+P+Q
  refine ⟨maskDenom k B,Prod.ext ?_ ?_⟩
  · apply R_ext k
    intro n
    change coord k (mask k B*x.1) n=coord k (mask k B*y.1) n
    by_cases hn:B≤n
    · simp [hn,hN n (by dsimp [B] at hn; omega),
        hM n (by dsimp [B] at hn; omega),h1]
    · simp [hn]
  · apply R_ext k
    intro n
    change coord k (mask k B*x.2) n=coord k (mask k B*y.2) n
    by_cases hn:B≤n
    · simp [hn,hP n (by dsimp [B] at hn; omega),
        hQ n (by dsimp [B] at hn; omega),h2]
    · simp [hn]

theorem tailQuot_isLocalized : IsLocalizedModule (denom k) (tailQuot k) where
  map_units := by
    intro c
    have eq : algebraMap (R k) (Module.End (R k) (k × k)) c.val=1 := by
      apply LinearMap.ext
      intro z
      change (tail k c.val*z.1,tail k c.val*z.2) = z
      rw [c.property]
      simp
    rw [eq]
    exact isUnit_one
  surj := by
    intro y
    obtain ⟨x,hx⟩ := tailQuot_surj k y
    exact ⟨(x,1),by simpa using hx.symm⟩
  exists_of_eq := by
    intro a b hab
    obtain ⟨x,rfl⟩ := (K k).mkQ_surjective a
    obtain ⟨y,rfl⟩ := (K k).mkQ_surjective b
    have h : tailVec k x=tailVec k y := hab
    obtain ⟨c,hc⟩ := same_tailVec_mask k x y h
    refine ⟨c,?_⟩
    change c.val • q k x=c.val • q k y
    rw [← map_smul,← map_smul,hc]

/-- A genuine non-scalar k-linear endomorphism appearing after localization. -/
def projection : (k × k) →ₗ[k] (k × k) where
  toFun z := (z.1,0)
  map_add' a b := by simp
  map_smul' r a := by simp

theorem localized_notIMM : ¬ IsIMM k (k × k) := by
  intro h
  obtain ⟨I,hI⟩ := h (projection k)
  rcases Ideal.eq_bot_or_top I with h0|h1
  · have hm : ((1,0) : k×k)∈LinearMap.range (projection k) :=
      ⟨(1,0),rfl⟩
    rw [hI,h0,Submodule.bot_smul] at hm
    have hz : ((1,0):k×k)=0 := by simpa using hm
    have he : (1:k)=0 := congrArg Prod.fst hz
    exact one_ne_zero he
  · have hm : ((0,1) : k×k)∈I • (⊤ : Submodule k (k×k)) := by
      rw [h1,Submodule.top_smul]
      trivial
    rw [← hI] at hm
    obtain ⟨z,hz⟩ := hm
    have he : (0:k)=1 := congrArg Prod.snd hz
    exact zero_ne_one he

/-- Exact negative answer to the localization question, not a conditional
    theorem assuming endomorphisms of the localization lift. -/
theorem counterexample :
    Module.Finite (R k) (M k) ∧
    IsIMM (R k) (M k) ∧
    IsLocalization (denom k) k ∧
    IsLocalizedModule (denom k) (tailQuot k) ∧
    ¬ IsIMM k (k × k) :=
  ⟨M_finite k,M_isIMM k,localized_ring k,tailQuot_isLocalized k,localized_notIMM k⟩

/-- In particular the exact Boolean-ring example over F2. -/
theorem binary_counterexample :
    Module.Finite (R (ZMod 2)) (M (ZMod 2)) ∧
    IsIMM (R (ZMod 2)) (M (ZMod 2)) ∧
    IsLocalization (denom (ZMod 2)) (ZMod 2) ∧
    IsLocalizedModule (denom (ZMod 2)) (tailQuot (ZMod 2)) ∧
    ¬ IsIMM (ZMod 2) (ZMod 2 × ZMod 2) :=
  counterexample (ZMod 2)

end
end IMM28
