/-
Ordinary multiplication of the actual native tensor word algebra agrees
with the homogeneous word embeddings. All identities are proved on
native tensor-product bases and extended by linearity.
-/
module
public import P032GradeIso
public import P032LengthIdeal
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section
noncomputable section
namespace P032Taylor
open scoped TensorProduct

variable {R X : Type} [CommRing R]
variable {U V W : Type} [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable (d : X → ℕ) (hd : ∀ x, 0<d x)
variable (b₁ : Module.Basis (Letter d 1) R U)
variable (b₂ : Module.Basis (Letter d 2) R V)
variable (b₃ : Module.Basis (Letter d 3) R W)

abbrev NativeWords (R X : Type) [CommRing R] := AddMonoidAlgebra R (WordKey X)

theorem word_concat₂_map :
    (wordEmbedTwo d hd b₁ b₂).comp (LinearMap.inr R V (U ⊗[R] U)) =
      (LinearMap.mul' R (NativeWords R X)).comp
        (TensorProduct.map (wordEmbedOne d hd b₁) (wordEmbedOne d hd b₁)) := by
  apply (b₁.tensorProduct b₁).ext
  rintro ⟨i,j⟩
  simp only [Module.Basis.tensorProduct_apply,LinearMap.comp_apply,LinearMap.inr_apply,
    TensorProduct.map_tmul,LinearMap.mul'_apply]
  have he := wordEmbedTwo_basis d hd b₁ b₂ (.inr (i,j))
  simp only [Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Module.Basis.tensorProduct_apply] at he
  change wordEmbedTwo d hd b₁ b₂ (0,b₁ i ⊗ₜ[R] b₁ j) = _ at he
  rw [he,wordEmbedOne_basis,wordEmbedOne_basis,AddMonoidAlgebra.single_mul_single,mul_one]
  rfl

theorem word_concat₂ (u u' : U) :
    wordEmbedTwo d hd b₁ b₂ (0,u ⊗ₜ[R] u') =
      wordEmbedOne d hd b₁ u * wordEmbedOne d hd b₁ u' := by
  have h := congrArg (fun f : (U ⊗[R] U) →ₗ[R] NativeWords R X => f (u ⊗ₜ[R] u'))
    (word_concat₂_map d hd b₁ b₂)
  simpa using h

def threeFromOne : FromOne R U V →ₗ[R] Words₃ R U V W :=
  (LinearMap.inr R W (FromOne R U V × (V ⊗[R] U))).comp
    (LinearMap.inl R (FromOne R U V) (V ⊗[R] U))

def threeFromTwo : V ⊗[R] U →ₗ[R] Words₃ R U V W :=
  (LinearMap.inr R W (FromOne R U V × (V ⊗[R] U))).comp
    (LinearMap.inr R (FromOne R U V) (V ⊗[R] U))

theorem word_concat₁₂_map :
    (wordEmbedThree d hd b₁ b₂ b₃).comp threeFromOne =
      (LinearMap.mul' R (NativeWords R X)).comp
        (TensorProduct.map (wordEmbedOne d hd b₁) (wordEmbedTwo d hd b₁ b₂)) := by
  let b := b₂.prod (b₁.tensorProduct b₁)
  apply (b₁.tensorProduct b).ext
  rintro ⟨i,j⟩
  simp only [Module.Basis.tensorProduct_apply,LinearMap.comp_apply,
    TensorProduct.map_tmul,LinearMap.mul'_apply]
  have he := wordEmbedThree_basis d hd b₁ b₂ b₃ (.inr (.inl (i,j)))
  simp only [Module.Basis.prod_apply,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
    LinearMap.inr_apply,LinearMap.inl_apply,Module.Basis.tensorProduct_apply] at he
  rw [← Module.Basis.prod_apply b₂ (b₁.tensorProduct b₁) j] at he
  change wordEmbedThree d hd b₁ b₂ b₃ (0,(b₁ i ⊗ₜ[R] b j,0)) = _ at he
  change wordEmbedThree d hd b₁ b₂ b₃ (0,(b₁ i ⊗ₜ[R] b j,0)) = _
  rw [he,wordEmbedOne_basis]
  have hb := wordEmbedTwo_basis d hd b₁ b₂ j
  change wordEmbedTwo d hd b₁ b₂ (b j) = _ at hb
  rw [hb,AddMonoidAlgebra.single_mul_single,mul_one]
  rcases j with j|⟨j,k⟩ <;> rfl

theorem word_concat₂₁_map :
    (wordEmbedThree d hd b₁ b₂ b₃).comp threeFromTwo =
      (LinearMap.mul' R (NativeWords R X)).comp
        (TensorProduct.map ((wordEmbedTwo d hd b₁ b₂).comp
          (LinearMap.inl R V (U ⊗[R] U))) (wordEmbedOne d hd b₁)) := by
  apply (b₂.tensorProduct b₁).ext
  rintro ⟨i,j⟩
  simp only [Module.Basis.tensorProduct_apply,LinearMap.comp_apply,
    TensorProduct.map_tmul,LinearMap.mul'_apply,LinearMap.inl_apply]
  have he := wordEmbedThree_basis d hd b₁ b₂ b₃ (.inr (.inr (i,j)))
  simp only [Module.Basis.prod_apply,Sum.elim_inr,Sum.elim_inl,Function.comp_apply,
    LinearMap.inr_apply,LinearMap.inl_apply,Module.Basis.tensorProduct_apply] at he
  change wordEmbedThree d hd b₁ b₂ b₃ (0,(0,b₂ i ⊗ₜ[R] b₁ j)) = _ at he
  change wordEmbedThree d hd b₁ b₂ b₃ (0,(0,b₂ i ⊗ₜ[R] b₁ j)) = _
  rw [he,wordEmbedOne_basis]
  have hb := wordEmbedTwo_basis d hd b₁ b₂ (.inl i)
  rw [Module.Basis.prod_apply] at hb
  change wordEmbedTwo d hd b₁ b₂ (b₂ i,0) = _ at hb
  rw [hb,AddMonoidAlgebra.single_mul_single,mul_one]
  rfl


theorem word_concat₁₂ (u : U) (t : Words₂ R U V) :
    wordEmbedThree d hd b₁ b₂ b₃ (0,(u ⊗ₜ[R] t,0)) =
      wordEmbedOne d hd b₁ u * wordEmbedTwo d hd b₁ b₂ t := by
  have hh := congrArg (fun f : FromOne R U V →ₗ[R] NativeWords R X => f (u ⊗ₜ[R] t))
    (word_concat₁₂_map d hd b₁ b₂ b₃)
  simpa [threeFromOne] using hh

theorem word_concat₂₁ (v : V) (u : U) :
    wordEmbedThree d hd b₁ b₂ b₃ (0,(0,v ⊗ₜ[R] u)) =
      wordEmbedTwo d hd b₁ b₂ (v,0) * wordEmbedOne d hd b₁ u := by
  have hh := congrArg (fun f : (V ⊗[R] U) →ₗ[R] NativeWords R X => f (v ⊗ₜ[R] u))
    (word_concat₂₁_map d hd b₁ b₂ b₃)
  simpa [threeFromTwo] using hh

end P032Taylor
