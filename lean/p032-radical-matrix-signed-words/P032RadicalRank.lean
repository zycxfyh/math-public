/- Candidate: exact linear-coordinate slice of a minimal square-zero-radical
free resolution. Not an A-infinity algebra model or a counterexample to Q5.3.9. -/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
namespace P032
variable (K : Type*) [Field K]
abbrev Top (n : ℕ) := Fin n → K
abbrev Rad (e n : ℕ) := Fin e × Fin n → K
abbrev FreeSlice (e n : ℕ) := Top K n × Rad K e n

/-- Minimal differential in coordinates, zero on the radical and with
image entirely in the radical of the next degree. -/
def diff {e p q : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (x : FreeSlice K e p) : FreeSlice K e q := (0,D x.1)

/-- Exactness in the middle of the literal coordinate complex. -/
def ExactSlice {e p q r : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) : Prop :=
  ∀ x : FreeSlice K e p, diff K D x=0 ↔
    ∃ y : FreeSlice K e r, diff K U y=x

theorem exact_injective {e p q r : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (h : ExactSlice K D U) :
    Function.Injective D := by
  intro a b he
  have hzero : diff K D (a-b,0)=0 := by simp [diff,map_sub,he]
  obtain ⟨y,hy⟩ := (h (a-b,0)).mp hzero
  have h1 : (0:Top K p)=a-b := congrArg Prod.fst hy
  exact sub_eq_zero.mp h1.symm

theorem exact_surjective {e p q r : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (h : ExactSlice K D U) :
    Function.Surjective U := by
  intro z
  obtain ⟨y,hy⟩ := (h (0,z)).mp (by simp [diff])
  exact ⟨y.1,congrArg Prod.snd hy⟩

/-- For adjacent positive degrees with exactness on both sides, the
reduced differential is a linear equivalence. -/
theorem exact_bijective {e p q r s : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (L : Top K q →ₗ[K] Rad K e s)
    (h : ExactSlice K D U) (h' : ExactSlice K L D) :
    Function.Bijective D :=
  ⟨exact_injective K D U h,exact_surjective K L D h'⟩

theorem exact_rank_recurrence {e p q r s : ℕ} (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (L : Top K q →ₗ[K] Rad K e s)
    (h : ExactSlice K D U) (h' : ExactSlice K L D) : p=e*q := by
  let E := LinearEquiv.ofBijective D (exact_bijective K D U L h h')
  have H := E.finrank_eq
  simpa [Top,Rad] using H

/-- A strict generator lift factors D ∘ J through the radical of the
previous generator submodule. J is the inclusion on residue generators;
B is the induced radical inclusion. No injectivity assumption on B needed. -/
theorem strict_rank_bound {e p q r v w : ℕ}
    (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (h : ExactSlice K D U)
    (J : Top K v →ₗ[K] Top K p) (hj : Function.Injective J)
    (B : Rad K e w →ₗ[K] Rad K e q)
    (G : Top K v →ₗ[K] Rad K e w)
    (hfac : D.comp J=B.comp G) : v≤e*w := by
  have hd := exact_injective K D U h
  have hg : Function.Injective G := by
    intro a b hab
    apply hj
    apply hd
    have ha := congrArg (fun f : Top K v →ₗ[K] Rad K e q => f a) hfac
    have hb := congrArg (fun f : Top K v →ₗ[K] Rad K e q => f b) hfac
    exact ha.trans ((congrArg B hab).trans hb.symm)
  let E := LinearEquiv.ofInjective G hg
  have he := E.finrank_eq
  have hle := Submodule.finrank_le (LinearMap.range G)
  have hh : Module.finrank K (Top K v) ≤ Module.finrank K (Rad K e w) :=
    he.le.trans hle
  simpa [Top,Rad] using hh

theorem strict_gap_impossible {e p q r v : ℕ}
    (D : Top K p →ₗ[K] Rad K e q)
    (U : Top K r →ₗ[K] Rad K e p) (h : ExactSlice K D U)
    (J : Top K v →ₗ[K] Top K p) (hj : Function.Injective J)
    (B : Rad K e 0 →ₗ[K] Rad K e q)
    (G : Top K v →ₗ[K] Rad K e 0)
    (hfac : D.comp J=B.comp G) (hv : 0<v) : False := by
  have hle := strict_rank_bound K D U h J hj B G hfac
  simp at hle
  omega

#print axioms exact_injective
#print axioms exact_surjective
#print axioms exact_rank_recurrence
#print axioms strict_rank_bound
#print axioms strict_gap_impossible
end P032

