import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Multiset.MapFold
import Lean.Elab.Tactic.Omega

/-! UNCOMPILED. Native spectral trace data for a single endomorphism over
a closed field. Induct on dimension by one genuine eigenline and a
native complement. No assumed simultaneous triangularization, no
charpoly power-root API or numerical eigenvalue computation. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
universe u v
variable {K : Type*} [Field K] [IsAlgClosed K]
variable {U : Type u} {V : Type v} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem trace_product_diagonal (F : Module.End K (U×V)) :
    LinearMap.trace K (U×V) F =
      LinearMap.trace K U ((LinearMap.fst K U V).comp (F.comp (LinearMap.inl K U V)))+
      LinearMap.trace K V ((LinearMap.snd K U V).comp (F.comp (LinearMap.inr K U V))) := by
  let a:U×V→ₗ[K] U := (LinearMap.fst K U V).comp F
  let b:U×V→ₗ[K] V := (LinearMap.snd K U V).comp F
  have hF : F=(LinearMap.inl K U V).comp a+(LinearMap.inr K U V).comp b := by
    ext x <;> simp [a,b]
  calc
    _ = LinearMap.trace K (U×V) ((LinearMap.inl K U V).comp a)+
        LinearMap.trace K (U×V) ((LinearMap.inr K U V).comp b) := by rw [←map_add,←hF]
    _ = LinearMap.trace K U (a.comp (LinearMap.inl K U V))+
        LinearMap.trace K V (b.comp (LinearMap.inr K U V)) := by
      rw [LinearMap.trace_comp_comm' a (LinearMap.inl K U V),
        LinearMap.trace_comp_comm' b (LinearMap.inr K U V)]
    _ = _ := rfl

variable {T : Type u} [AddCommGroup T] [Module K T] [FiniteDimensional K T]

/-- A scalar action on the invariant first coordinate and the actual induced
action G on the second survive every power of F. -/
theorem product_axis_power (F : Module.End K (K×T)) (lam : K)
    (h : ∀ a : K,F (a,0)=(lam*a,0)) (n : ℕ) (a : K) :
    (F^n) (a,0)=(lam^n*a,0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,h,pow_succ'] <;> simp [mul_assoc]

theorem product_second_power (F : Module.End K (K×T)) (G : Module.End K T)
    (h : ∀ a : K,∀ y:T,(F (a,y)).2=G y) (n : ℕ) (x : K×T) :
    ((F^n) x).2=(G^n) x.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    have hh := h ((F^n) x).1 ((F^n) x).2
    change (F ((F^n) x)).2=G (((G^n) x.2))
    rw [←ih]
    exact hh

theorem trace_product_power (F : Module.End K (K×T)) (G : Module.End K T) (lam : K)
    (ha : ∀ a : K,F (a,0)=(lam*a,0))
    (hb : ∀ a : K,∀ y:T,(F (a,y)).2=G y) (n : ℕ) :
    LinearMap.trace K (K×T) (F^n)=lam^n+LinearMap.trace K T (G^n) := by
  rw [trace_product_diagonal]
  have hA : (LinearMap.fst K K T).comp ((F^n).comp (LinearMap.inl K K T)) =
      (lam^n : K) • (1 : Module.End K K) := by
    apply LinearMap.ext
    intro x
    change ((F^n) (x,0)).1=lam^n*x
    rw [product_axis_power F lam ha]
  have hG : (LinearMap.snd K K T).comp ((F^n).comp (LinearMap.inr K K T))=G^n := by
    apply LinearMap.ext
    intro y
    exact product_second_power F G hb n (0,y)
  rw [hA,hG,map_smul,LinearMap.trace_one]
  simp [smul_eq_mul]

/-- If the scalar on the invariant line vanishes and G^n vanishes, the
full endomorphism vanishes after one extra power. -/
theorem product_power_zero (F : Module.End K (K×T)) (G : Module.End K T) (n : ℕ)
    (ha : ∀ a : K,F (a,0)=(0,0))
    (hb : ∀ a : K,∀ y:T,(F (a,y)).2=G y) (hg : G^n=0) :
    F^(n+1)=0 := by
  apply LinearMap.ext
  intro x
  have hs := product_second_power F G hb n x
  rw [hg,LinearMap.zero_apply] at hs
  rw [pow_succ',Module.End.mul_apply]
  have hxeq : (F^n) x=(((F^n) x).1,0) := Prod.ext rfl hs
  rw [hxeq,ha] <;> rfl

/-- Actual spectral list, with multiplicities and a constructive all-zero
criterion valid for this very endomorphism. The list is not postulated. -/
theorem spectral_trace_data_aux (n : ℕ) :
    ∀ (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W=n → ∀ f : Module.End K W,
        ∃ s : Multiset K,s.card=n ∧
          (∀ k : ℕ,LinearMap.trace K W (f^k)=(s.map (fun lam=>lam^k)).sum) ∧
          ((∀ lam∈s,lam=0)→f^n=0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hd f
    by_cases hn : n=0
    · haveI : Subsingleton W := Module.finrank_zero_iff.mp (hd.trans hn)
      refine ⟨0,by simp [hn],?_,?_⟩
      · intro k
        have he : f^k=0 := Subsingleton.elim _ _
        simp [he]
      · intro _
        exact Subsingleton.elim _ _
    haveI : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0<Module.finrank K W)
    obtain ⟨lam,hlam⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v,hv⟩ := hlam.exists_hasEigenvector
    have hv0 : v≠0 := hv.2
    have hfv : f v=lam • v := Module.End.mem_eigenspace_iff.mp hv.1
    let L:=Submodule.span K {v}
    obtain ⟨T,hcomp⟩ := L.exists_isCompl
    let E : (K×T) ≃ₗ[K] W :=
      ((LinearEquiv.toSpanNonzeroSingleton K W v hv0).prodCongr (LinearEquiv.refl K T)).trans
        (L.prodEquivOfIsCompl T hcomp)
    have hEaxis (a : K) : E (a,0)=a • v := by
      simp [E,Submodule.coe_prodEquivOfIsCompl']
    have hdimE := E.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self,hd] at hdimE
    have hdimT : Module.finrank K T<n := by omega
    let F : Module.End K (K×T) := E.symm.conj f
    let G : Module.End K T := (LinearMap.snd K K T).comp (F.comp (LinearMap.inr K K T))
    have ha (a : K) : F (a,0)=(lam*a,0) := by
      change E.symm (f (E (a,0)))=(lam*a,0)
      apply E.injective
      rw [E.apply_symm_apply,hEaxis,hEaxis,map_smul,hfv,smul_smul,mul_comm a lam]
    have hb (a : K) (y:T) : (F (a,y)).2=G y := by
      have hxy : (a,y)=(a,0)+(0,y) := by ext <;> simp
      rw [hxy,map_add,ha]
      simp [G]
    obtain ⟨s,hs,ht,hnil⟩ := ih (Module.finrank K T) hdimT T rfl G
    have hcard : (lam ::ₘ s).card=n := by rw [Multiset.card_cons,hs]; omega
    have hconj (k : ℕ) : F^k=E.symm.conj (f^k) := by
      change (E.symm.conjRingEquiv f)^k=E.symm.conjRingEquiv (f^k)
      exact (map_pow E.symm.conjRingEquiv f k).symm
    refine ⟨lam ::ₘ s,hcard,?_,?_⟩
    · intro k
      calc
        _ = LinearMap.trace K (K×T) (E.symm.conj (f^k)) :=
          (LinearMap.trace_conj' (f^k) E.symm).symm
        _ = LinearMap.trace K (K×T) (F^k) := by rw [hconj]
        _ = lam^k+LinearMap.trace K T (G^k) := trace_product_power F G lam ha hb k
        _ = _ := by simp [ht k]
    · intro hall
      have hlam0 : lam=0 := hall lam (by simp)
      have hG0 := hnil (fun a ha'=>hall a (by simp [ha']))
      have hF0 := product_power_zero F G (Module.finrank K T)
        (fun a=>by simpa [hlam0] using ha a) hb hG0
      have hFn : F^n=0 := by
        rw [show n=Module.finrank K T+1 by omega]
        exact hF0
      apply E.symm.conj.injective
      rw [←hconj,hFn,map_zero]

theorem spectral_trace_data {W : Type u} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (f : Module.End K W) :
    ∃ s : Multiset K,s.card=Module.finrank K W ∧
      (∀ k : ℕ,LinearMap.trace K W (f^k)=(s.map (fun lam=>lam^k)).sum) ∧
      ((∀ lam∈s,lam=0)→f^(Module.finrank K W)=0) :=
  spectral_trace_data_aux (Module.finrank K W) W rfl f

-- #print axioms trace_product_diagonal
-- #print axioms trace_product_power
-- #print axioms spectral_trace_data
end RankFiveHalfRoot
