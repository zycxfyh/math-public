import RankFiveEigenline
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace RankFiveCommonEigenline
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveEigenline
universe u v
variable {K : Type u} [Field K] [IsAlgClosed K]

def CommonLine {V : Type v} [AddCommGroup V] [Module K V]
    (A B : Module.End K V) : Prop :=
  ∃w : V,w≠0 ∧ A w=0 ∧ ∃lam : K,B w=lam • w

/-- Strong induction on native finite dimension. A nonzero, non-injective
quadratic pencil has a proper nonzero common invariant kernel. The
original (★), every scalar, and A⁴=0 are inherited by the restriction. -/
theorem common_eigenline_aux (a ε b1 b0 : K) (ha : a≠0)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V=n → Nontrivial V →
    ∀(A B : Module.End K V),FourZero A → Affine A B a ε b1 b0 → CommonLine A B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hd hnt A B hA h
    letI : Nontrivial V := hnt
    classical
    by_cases hi : ∃β : K,a+(2*ε-1)*β≠0 ∧ Function.Injective (quad (B+β • A) b1 b0)
    · obtain ⟨β,hβ,hinj⟩:=hi
      exact common_eigenline_of_injective A B a ε b1 b0 β hA hβ h hinj
    by_cases hnz : ∃β : K,a+(2*ε-1)*β≠0 ∧ quad (B+β • A) b1 b0≠0
    · obtain ⟨β,hβ,hP⟩:=hnz
      let P:=quad (B+β • A) b1 b0
      let S:=LinearMap.ker P
      have hs0 : S≠⊥ := by
        intro hs
        apply hi
        exact ⟨β,hβ,LinearMap.ker_eq_bot.mp hs⟩
      have hsT : S≠⊤ := by
        intro hs
        apply hP
        ext w
        have hm : w∈S := by rw [hs]; exact Submodule.mem_top
        exact hm
      have hpos : 0<Module.finrank K S :=
        Nat.pos_of_ne_zero (fun e=>hs0 (Submodule.finrank_eq_zero.mp e))
      letI : Nontrivial S := Module.nontrivial_of_finrank_pos hpos
      have hlt : Module.finrank K S<n := hd ▸ Submodule.finrank_lt hsT
      have hS : Stable A B S := kernel_stable A B a ε b1 b0 β hβ h
      obtain ⟨z,hz,hAz,lam,hBz⟩ := ih (Module.finrank K S) hlt S rfl inferInstance
        (A.restrict hS.1) (B.restrict hS.2)
        (restrict_four_zero A B S hS hA) (restrict_affine A B S hS a ε b1 b0 h)
      refine ⟨z.1,?_,?_,lam,?_⟩
      · intro e
        exact hz (Subtype.ext e)
      · exact congrArg Subtype.val hAz
      · exact congrArg Subtype.val hBz
    · exact common_eigenline_of_zero_pencil A B a ε b1 b0 ha hTwo hThree hA (by
        intro β hβ
        by_contra hn
        exact hnz ⟨β,hβ,hn⟩)

theorem common_eigenline {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]
    (A B : Module.End K V) (a ε b1 b0 : K) (ha : a≠0)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (hA : FourZero A) (h : Affine A B a ε b1 b0) : CommonLine A B :=
  common_eigenline_aux a ε b1 b0 ha hTwo hThree (Module.finrank K V)
    V rfl inferInstance A B hA h

#print axioms common_eigenline_aux
#print axioms common_eigenline
end RankFiveCommonEigenline
