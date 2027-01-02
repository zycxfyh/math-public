import RankFiveDimThreeOriginal
import RankFiveCanonical
import Mathlib.LinearAlgebra.Span.Basic
import Lean.Elab.Tactic.Omega

/-! UNCOMPILED. Actual surjective morphism flag lift with a one-dimensional
annihilated stable kernel. The quotient's flag is consumed, not assumed to
hold on the original algebra. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveGonshorFlag

variable {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q]

theorem lift_flag_one_line
    (m : Mul K V) (M : Mul K Q) (ω : V→ₗ[K] K) (η : Q→ₗ[K] K)
    (e w : V) (q : V→ₗ[K] Q) (hs : Function.Surjective q)
    (hm : ∀ x y, q (m x y)=M (q x) (q y))
    (hω : ∀ x, η (q x)=ω x)
    (hw : w≠0) (hker : LinearMap.ker q=Submodule.span K {w})
    (he : ∀ x∈LinearMap.ker q, m e x∈LinearMap.ker q)
    (hn : ∀ x∈LinearMap.ker ω, ∀ y∈LinearMap.ker q, m x y=0)
    (hf : GeneticFlag M η (q e)) : GeneticFlag m ω e := by
  classical
  obtain ⟨hwt,n,F,hF0,hFn,hstep,hstable,hlower⟩ := hf
  let G : ℕ→Submodule K V
    | 0 => ⊥
    | i+1 => (F i).comap q
  have hg0 : G 0=⊥ := rfl
  have hG (i : ℕ) : G (i+1)=(F i).comap q := rfl
  have hg1 : G 1=LinearMap.ker q := by
    rw [hG,hF0]
    rfl
  have hgLast : G (n+1)=LinearMap.ker ω := by
    rw [hG,hFn]
    ext x
    change η (q x)=0 ↔ ω x=0
    rw [hω]
  refine ⟨by simpa only [hω] using hwt,n+1,G,hg0,hgLast,?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      refine ⟨w,?_,?_⟩
      · rw [hg0]; simpa using hw
      · rw [hg0,hg1,hker,bot_sup_eq]
    | succ i =>
      have hi' : i<n := by omega
      obtain ⟨a,ha,hnext⟩ := hstep i hi'
      obtain ⟨v,hv⟩ := hs a
      refine ⟨v,?_,?_⟩
      · rw [hG]
        intro hv'
        exact ha (by simpa [hv] using hv')
      · rw [hG,hG,hnext]
        ext x
        constructor
        · intro hx
          change q x∈F i⊔Submodule.span K {a} at hx
          obtain ⟨b,hb,c,hc,hbc⟩ := Submodule.mem_sup.mp hx
          obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hc
          have hsub : x-t • v ∈ (F i).comap q := by
            change q (x-t • v)∈F i
            rw [map_sub,map_smul,hv,←hbc,ht,add_sub_cancel_right]
            exact hb
          exact Submodule.mem_sup.mpr
            ⟨x-t • v,hsub,t • v,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,sub_add_cancel _ _⟩
        · intro hx
          obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
          obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hc
          change q (b+t • v)∈F i⊔Submodule.span K {a}
          rw [map_add,map_smul,hv]
          exact Submodule.mem_sup.mpr
            ⟨q b,hb,t • a,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩
  · intro i hi x hx
    cases i with
    | zero =>
      have hx0 : x=0 := by simpa [hg0] using hx
      simp [hx0,hg0]
    | succ i =>
      have hi' : i≤n := by omega
      rw [hG] at hx ⊢
      change q (m e x)∈F i
      rw [hm]
      exact hstable i hi' (q x) hx
  · intro i hi x hx y hy
    cases i with
    | zero =>
      have hy' : y∈LinearMap.ker q := by simpa [hg1] using hy
      rw [hn x hx y hy',hg0]
      exact Submodule.zero_mem _
    | succ i =>
      have hi' : i<n := by omega
      rw [hG] at hy ⊢
      change q (m x y)∈F i
      rw [hm]
      have hx' : q x∈LinearMap.ker η := by
        change η (q x)=0
        rw [hω]
        exact hx
      exact hlower i hi' (q x) hx' (q y) hy

/-- Actual canonical basis implies the exact flag structure used by the
earlier closed-field theorem. No arbitrary basis or flag lift assumption. -/
theorem basis_to_flag (m : Mul K V) (ω : V→ₗ[K] K) (e : V)
    (h : RankFiveCanonical.CanonicalBasis m ω e) : GeneticFlag m ω e := by
  classical
  obtain ⟨he,n,B,hB0,hwt,hstable,hlower⟩ := h
  let b : Fin n→V := fun i=>B i.succ
  let F : ℕ→Submodule K V := RankFiveCanonical.earlier b
  have hw (i : Fin n) : ω (b i)=0 := hwt i
  have hmono {i j : ℕ} (hij : i≤j) : F i≤F j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact Submodule.subset_span ⟨k,hk.trans_le hij,rfl⟩
  have hfull : F n=LinearMap.ker ω := by
    rw [show F n=Submodule.span K (Set.range b) from RankFiveCanonical.earlier_full b]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hw i
    · intro x hx
      have hx0 : ω x=0 := hx
      have hsum := B.sum_repr x
      have hcoeff : B.repr x 0=0 := by
        have h := congrArg ω hsum
        rw [map_sum,Fin.sum_univ_succ] at h
        simp only [map_smul,smul_eq_mul,hB0,he,hwt,mul_one,mul_zero,Finset.sum_const_zero,add_zero,hx0] at h
        exact h
      rw [←hsum,Fin.sum_univ_succ,hcoeff,zero_smul,zero_add]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨he,n,F,RankFiveCanonical.earlier_zero b,hfull,?_,?_,?_⟩
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    refine ⟨b j,?_,RankFiveCanonical.earlier_succ b i hi⟩
    intro hm
    have hcomap : F i ≤ LinearMap.ker (B.coord j.succ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      change B.coord j.succ (B k.succ)=0
      have hne : k.succ≠j.succ := by
        intro h
        have h' : k=j := Fin.succ_injective _ h
        subst k
        exact (Nat.lt_irrefl i) hk
      simp [hne,Ne.symm hne]
    have hh := hcomap hm
    change B.coord j.succ (B j.succ)=0 at hh
    simpa using hh
  · intro i hi x hx
    have hkeep : F i≤(F i).comap (m e) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact hmono (by omega : j.val+1 ≤ i) (hstable j)
    exact hkeep hx
  · intro i hi x hx y hy
    have hdrop : F (i+1)≤(F i).comap (m x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact hmono (by omega : j.val ≤ i) (hlower j x hx)
    exact hdrop hy

-- #print axioms lift_flag_one_line
-- #print axioms basis_to_flag
end RankFiveHalfRoot
