/-
  Chain coordinates induced by exactness and minimality. No isomorphism
  or Betti number is given as part of a competing resolution.
-/
module
public import P032Covers
public import P032Products
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
noncomputable section
namespace P032Taylor
open IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R] {x y z : R}
variable {A B C : Type} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The first three differentials, exact at the middle two terms. We
normalize degree zero to R. The image in degree zero is specified separately. -/
structure Beginning (R A B C : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] where
  f : A →ₗ[R] R
  g : B →ₗ[R] A
  h : C →ₗ[R] B
  exact₁ : ∀ a, f a = 0 ↔ ∃ b, g b = a
  exact₂ : ∀ b, g b = 0 ↔ ∃ c, h c = b
  min₁ : MinimalCover f
  min₂ : MinimalCover g
  min₃ : MinimalCover h

/-- These isomorphisms are constructed below, not postulated. -/
structure Coordinates (x y z : R) (s : Beginning R A B C) where
  e : Three R ≃ₗ[R] A
  u : Three R ≃ₗ[R] B
  v : R ≃ₗ[R] C
  comm₁ : ∀ a, s.f (e a) = d₁ x y z a
  comm₂ : ∀ b, s.g (u b) = e (d₂ x y z b)
  comm₃ : ∀ c, s.h (v c) = u (d₃ x y z c)

theorem in_maximal {a : Three R} (h : reduce (residue R) a = 0) :
    a ∈ maximalIdeal R • (⊤ : Submodule R (Three R)) := by
  have h₁ : residue R a.1 = 0 := congrArg (fun t => t.1) h
  have h₂ : residue R a.2.1 = 0 := congrArg (fun t => t.2.1) h
  have h₃ : residue R a.2.2 = 0 := congrArg (fun t => t.2.2) h
  rw [expand_three a]
  exact add_mem (add_mem
    (Submodule.smul_mem_smul ((residue_eq_zero_iff _).mp h₁) Submodule.mem_top)
    (Submodule.smul_mem_smul ((residue_eq_zero_iff _).mp h₂) Submodule.mem_top))
    (Submodule.smul_mem_smul ((residue_eq_zero_iff _).mp h₃) Submodule.mem_top)

theorem reduce_row {a b : A} (l : A →ₗ[R] R)
    (h : a - b ∈ maximalIdeal R • (⊤ : Submodule R A)) :
    residue R (l a) = residue R (l b) := by
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub]
  refine Submodule.smul_induction_on (p := fun n => residue R (l n) = 0) h ?_ ?_
  · intro r hr v _
    rw [map_smul,smul_eq_mul,map_mul,(residue_eq_zero_iff _).mpr hr,zero_mul]
  · intro p q hp hq
    rw [map_add,map_add,hp,hq,add_zero]

theorem reduce_vector {a b : A} (l : A →ₗ[R] Three R)
    (h : a - b ∈ maximalIdeal R • (⊤ : Submodule R A)) :
    reduce (residue R) (l a) = reduce (residue R) (l b) := by
  apply Prod.ext
  · exact reduce_row ((LinearMap.fst R R (R × R)).comp l) h
  apply Prod.ext
  · exact reduce_row ((LinearMap.fst R R R).comp ((LinearMap.snd R R (R × R)).comp l)) h
  · exact reduce_row ((LinearMap.snd R R R).comp ((LinearMap.snd R R (R × R)).comp l)) h

variable [IsDomain R]
variable [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]

theorem comparison (s : Beginning R A B C) (reg : Regular x y z)
    (hx : residue R x = 0) (hy : residue R y = 0) (hz : residue R z = 0)
    (im : ∀ r, (∃ a, d₁ x y z a = r) ↔ ∃ a, s.f a = r) :
    Nonempty (Coordinates x y z s) := by
  obtain ⟨_,mb,mc⟩ := minimal (residue R) x y z hx hy hz
  have mf : MinimalCover (d₁ x y z) := by
    intro a ha
    obtain ⟨b,rfl⟩ := (exact₁ reg a).mp ha
    exact in_maximal (mb b)
  obtain ⟨e,he⟩ := mf.equivalent s.min₁ im
  have mg : MinimalCover (e.toLinearMap.comp (d₂ x y z)) := by
    intro b hb
    have zero : d₂ x y z b = 0 := e.injective (hb.trans (map_zero e).symm)
    obtain ⟨c,rfl⟩ := (exact₂ reg b).mp zero
    exact in_maximal (mc c)
  have ig : ∀ a, (∃ b, (e.toLinearMap.comp (d₂ x y z)) b = a) ↔ ∃ b, s.g b = a := by
    intro a
    rw [← s.exact₁]
    obtain ⟨w,rfl⟩ := e.surjective a
    rw [he]
    change (∃ b, e (d₂ x y z b) = e w) ↔ D₁ x y z w = 0
    simp only [e.injective.eq_iff]
    exact (exact₁ reg w).symm
  obtain ⟨u,hu⟩ := mg.equivalent s.min₂ ig
  have mh : MinimalCover (u.toLinearMap.comp (d₃ x y z)) := by
    intro c hc
    have zero : d₃ x y z c = 0 := u.injective (hc.trans (map_zero u).symm)
    have eq : c = 0 := exact₃ reg (zero.trans (map_zero (d₃ x y z)).symm)
    rw [eq]
    exact Submodule.zero_mem _
  have ih : ∀ b, (∃ c, (u.toLinearMap.comp (d₃ x y z)) c = b) ↔ ∃ c, s.h c = b := by
    intro b
    rw [← s.exact₂]
    obtain ⟨w,rfl⟩ := u.surjective b
    rw [hu]
    change (∃ c, u (d₃ x y z c) = u w) ↔ e (d₂ x y z w) = 0
    rw [← map_zero e,e.injective.eq_iff]
    simp only [u.injective.eq_iff]
    exact (exact₂ reg w).symm
  obtain ⟨v,hv⟩ := mh.equivalent s.min₃ ih
  exact ⟨⟨e,u,v,he,hu,hv⟩⟩

end P032Taylor
