/-
Terminal projection from a genuinely graded quotient of the native
tensor-word algebra (with a homogeneous free basis), actual tensor
fibre multiplication, and the global unary strictness condition, to
the already qualified low-resolution obstruction.

The quotient multiplication is used only after residue base change.
Neither associativity of m₂ over R nor any higher Stasheff condition is
needed for this necessary-condition argument.
-/
module
public import P032Letter
public import P032AlphabetPositive
public import P032FibreTensor

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing
open scoped TensorProduct

variable {R X Q A B C : Type} [CommRing R] [IsLocalRing R] [Nontrivial R]
  [Ring Q] [Algebra R Q] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable (h : ℕ → Submodule R Q) [GradedAlgebra h]

def gradedMul {i j : ℕ} (a : h i) (b : h j) : h (i+j) :=
  ⟨a.val*b.val,SetLike.mul_mem_graded a.property b.property⟩

variable {s : Beginning R A B C}

/-- The indicated restrictions of the actual equation m₂ ⊗ k = μ ⊗ k
over the graded quotient. It is universally quantified on the
resolution module degrees, not on any word projections. -/
structure BinaryFibre (m : BinaryFragment s)
    (e₁ : h 1 ≃ₗ[R] A) (e₂ : h 2 ≃ₗ[R] B) (e₃ : h 3 ≃ₗ[R] C) : Prop where
  unit : (1 : ResidueField R) ⊗ₜ[R] m.p = (1 : ResidueField R) ⊗ₜ[R] (1:R)
  pair : ∀ a b : A, (1 : ResidueField R) ⊗ₜ[R] m.pair a b =
    (1 : ResidueField R) ⊗ₜ[R] e₂ (gradedMul h (e₁.symm a) (e₁.symm b))
  mix : ∀ a : A, ∀ b : B, (1 : ResidueField R) ⊗ₜ[R] m.mix a b =
    (1 : ResidueField R) ⊗ₜ[R] e₃ (gradedMul h (e₁.symm a) (e₂.symm b))
  rev : ∀ b : B, ∀ a : A, (1 : ResidueField R) ⊗ₜ[R] m.rev b a =
    (1 : ResidueField R) ⊗ₜ[R] e₃ (gradedMul h (e₂.symm b) (e₁.symm a))

variable (d : X → ℕ)
variable (rel : Submodule R (NativeWords R X))
variable (hr : rel ≤ lengthGrade R X 2)
variable (q : GradedQuotient (homGradeFamily R d) h
  (TwoSidedIdeal.span (rel : Set (NativeWords R X))))
variable (G : ℕ → Type) [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)]
variable (b : ∀ n, Module.Basis (Letter d n) R (G n))

/-- Extract LowPresentation from a full positively or nonnegatively
graded quadratic presentation. Positivity is proved from rank one in
degree zero; the relation kernel and word generation are proved from
the actual homogeneous ideal and quotient, rather than assumed. -/
def strict_projection
    (e₀ : h 0 ≃ₗ[R] R) (e₁ : h 1 ≃ₗ[R] A) (e₂ : h 2 ≃ₗ[R] B)
    (e₃ : h 3 ≃ₗ[R] C)
    (δ : ∀ n, h (n+1) →ₗ[R] h n)
    (strict : GlobalUnaryClosure d h q G b δ)
    (hdiff : ∀ c : C, e₂ (δ 2 (e₃.symm c)) = s.h c)
    (m : BinaryFragment s) (compat : BinaryFibre h m e₁ e₂ e₃) :
    LowPresentation s (G 1) (G 2) (G 3) := by
  let hd := alphabet_positive d h rel hr q e₀
  let T₁ := wordEmbedOne d hd (b 1)
  let T₂ := wordEmbedTwo d hd (b 1) (b 2)
  let T₃ := wordEmbedThree d hd (b 1) (b 2) (b 3)
  let H := actualHomogeneousMaps h d hd (b 1) (b 2) (b 3) q e₁ e₂ e₃
  let P := project_actual_quotient (lengthGrade R X) rel hr lengthGrade_zero_scalar
    T₁ T₂ T₃
    (fun x y hh => (gradeOneIso d hd (b 1)).injective (Subtype.ext hh))
    (fun x y hh => (gradeTwoIso d hd (b 1) (b 2)).injective (Subtype.ext hh))
    (wordEmbedOne_length d hd (b 1))
    (wordEmbedTwo_letter_length d hd (b 1) (b 2))
    (wordEmbedTwo_tensor_length d hd (b 1) (b 2)) H
  have ha (u : G 1) : (e₁.symm (P.one u)).val=q.q (T₁ u) := by
    change (e₁.symm (e₁ (q.onGrade 1 (gradeOneIso d hd (b 1) u)))).val=_
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hb0 (t : Words₂ R (G 1) (G 2)) : P.b t=H.f₂ t := by
    unfold P project_actual_quotient QuotientPieces.b
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, quotientEquivExact_mk]
  have hb (t : Words₂ R (G 1) (G 2)) :
      (e₂.symm (P.b t)).val=q.q (T₂ t) := by
    rw [hb0]
    change (e₂.symm (e₂ (q.onGrade 2 (gradeTwoIso d hd (b 1) (b 2) t)))).val=_
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hc0 (t : Words₃ R (G 1) (G 2) (G 3)) : P.allThree t=H.f₃ t := by
    unfold P project_actual_quotient QuotientPieces.allThree
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, quotientEquivExact_mk]
  have hc (t : Words₃ R (G 1) (G 2) (G 3)) :
      (e₃.symm (P.allThree t)).val=q.q (T₃ t) := by
    rw [hc0]
    change (e₃.symm (e₃ (q.onGrade 3 (gradeThreeIso d hd (b 1) (b 2) (b 3) t)))).val=_
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hunit : residue R m.p=1 := by
    simpa using reduce_row (LinearMap.id : R →ₗ[R] R)
      (residue_tmul_difference _ _ compat.unit)
  apply project_pieces P m hunit
  · intro u v
    have he : P.b (0,u ⊗ₜ[R] v)=e₂ (gradedMul h
        (e₁.symm (P.one u)) (e₁.symm (P.one v))) := by
      apply e₂.symm.injective
      apply Subtype.ext
      rw [LinearEquiv.symm_apply_apply,hb]
      change q.q (T₂ (0,u ⊗ₜ[R] v))=
        (e₁.symm (P.one u)).val*(e₁.symm (P.one v)).val
      rw [ha,ha]
      change q.q (wordEmbedTwo d hd (b 1) (b 2) (0,u ⊗ₜ[R] v))=_
      rw [word_concat₂,map_mul]
    rw [he]
    exact (residue_tmul_iff_fibre _ _).mp (compat.pair (P.one u) (P.one v)).symm
  · intro u t
    have he : P.j (u ⊗ₜ[R] t)=e₃ (gradedMul h
        (e₁.symm (P.one u)) (e₂.symm (P.b t))) := by
      apply e₃.symm.injective
      apply Subtype.ext
      rw [LinearEquiv.symm_apply_apply]
      change (e₃.symm (P.allThree (0,(u ⊗ₜ[R] t,0)))).val=_
      rw [hc]
      change q.q (T₃ (0,(u ⊗ₜ[R] t,0)))=
        (e₁.symm (P.one u)).val*(e₂.symm (P.b t)).val
      rw [ha,hb]
      change q.q (wordEmbedThree d hd (b 1) (b 2) (b 3) (0,(u ⊗ₜ[R] t,0)))=_
      rw [word_concat₁₂,map_mul]
    rw [he]
    exact (residue_tmul_iff_fibre _ _).mp (compat.mix (P.one u) (P.b t)).symm
  · intro v u
    have he : P.l (v ⊗ₜ[R] u)=e₃ (gradedMul h
        (e₂.symm (P.b (v,0))) (e₁.symm (P.one u))) := by
      apply e₃.symm.injective
      apply Subtype.ext
      rw [LinearEquiv.symm_apply_apply]
      change (e₃.symm (P.allThree (0,(0,v ⊗ₜ[R] u)))).val=_
      rw [hc]
      change q.q (T₃ (0,(0,v ⊗ₜ[R] u)))=
        (e₂.symm (P.b (v,0))).val*(e₁.symm (P.one u)).val
      rw [hb,ha]
      change q.q (wordEmbedThree d hd (b 1) (b 2) (b 3) (0,(0,v ⊗ₜ[R] u)))=_
      rw [word_concat₂₁,map_mul]
    rw [he]
    exact (residue_tmul_iff_fibre _ _).mp (compat.rev (P.b (v,0)) (P.one u)).symm
  · intro w
    obtain ⟨v,hv⟩ := strict 2 (by decide) w
    have hw : letterQuotient d 3 h q (b 3) w=e₃.symm (P.c w) := by
      apply Subtype.ext
      change q.q (letterWord d 3 (b 3) w)=
        (e₃.symm (P.allThree (w,(0,0)))).val
      rw [hc,letterThree_eq d hd (b 1) (b 2) (b 3)]
      rfl
    have hv' : letterQuotient d 2 h q (b 2) v=e₂.symm (P.b (v,0)) := by
      apply Subtype.ext
      change q.q (letterWord d 2 (b 2) v)=(e₂.symm (P.b (v,0))).val
      rw [hb,letterTwo_eq d hd (b 1) (b 2)]
      rfl
    refine ⟨v,?_⟩
    change P.b (v,0)=s.h (P.c w)
    rw [← hdiff,← hw,hv,hv',LinearEquiv.apply_symm_apply]

end P032Taylor
