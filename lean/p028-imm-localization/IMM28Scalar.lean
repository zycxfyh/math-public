/- P028: actual quotient of R² by the infinitely many three-line relations.
   Source candidate, uncompiled. Each line recurs cofinally, so K's
   finite-support property is proved rather than postulated. -/
import IMM28Ring
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit false
namespace IMM28
noncomputable section
variable (k : Type) [Field k]

abbrev V := R k × R k

def inLine (n : ℕ) (x y : k) : Prop :=
  (n%3=0 → y=0) ∧ (n%3=1 → x=0) ∧ (n%3=2 → x=y)

/-- Pointwise line relation. The finite support condition is automatic
    because a common eventual value would lie in all three distinct lines. -/
def K : Submodule (R k) (V k) where
  carrier := {z | ∀ n, inLine k n (coord k z.1 n) (coord k z.2 n)}
  zero_mem' := by intro n; simp [inLine]
  add_mem' := by
    intro x y hx hy n
    obtain ⟨hx0,hx1,hx2⟩ := hx n
    obtain ⟨hy0,hy1,hy2⟩ := hy n
    refine ⟨?_,?_,?_⟩
    · intro h; change coord k (x.2+y.2) n=0; simp [hx0 h,hy0 h]
    · intro h; change coord k (x.1+y.1) n=0; simp [hx1 h,hy1 h]
    · intro h; change coord k (x.1+y.1) n=coord k (x.2+y.2) n
      simp [hx2 h,hy2 h]
  smul_mem' := by
    intro r z hz n
    obtain ⟨h0,h1,h2⟩ := hz n
    refine ⟨?_,?_,?_⟩
    · intro h; change coord k (r*z.2) n=0; simp [h0 h]
    · intro h; change coord k (r*z.1) n=0; simp [h1 h]
    · intro h; change coord k (r*z.1) n=coord k (r*z.2) n; simp [h2 h]

theorem K_tail_zero (z : V k) (hz : z∈K k) :
    tail k z.1=0 ∧ tail k z.2=0 := by
  refine ⟨?_,?_⟩
  · have h := tail_eq_of_residue k z.1 0 1 (by decide) (fun n hn=> (hz n).2.1 hn)
    simpa using h
  · have h := tail_eq_of_residue k z.2 0 0 (by decide) (fun n hn=> (hz n).1 hn)
    simpa using h

theorem K_eventual_zero (z : V k) (hz : z∈K k) :
    ∃ N, ∀ n≥N, coord k z.1 n=0 ∧ coord k z.2 n=0 := by
  obtain ⟨hx,hy⟩ := K_tail_zero k z hz
  obtain ⟨N,hN⟩ := tail_spec k z.1
  obtain ⟨M,hM⟩ := tail_spec k z.2
  exact ⟨max N M,fun n hn=>⟨(hN n (le_trans (le_max_left _ _) hn)).trans hx,
    (hM n (le_trans (le_max_right _ _) hn)).trans hy⟩⟩

abbrev M := (V k) ⧸ K k
abbrev q : V k →ₗ[R k] M k := (K k).mkQ

def e1 : V k := (1,0)
def e2 : V k := (0,1)

theorem basis_two (z : V k) : z=z.1 • e1 k + z.2 • e2 k := by
  ext <;> simp [e1,e2]

theorem M_finite : Module.Finite (R k) (M k) :=
  Module.Finite.of_surjective (q k) (K k).mkQ_surjective

/-- Three single-coordinate relations used to test a putative ambient
    2-by-2 lift of a quotient endomorphism. -/
theorem delta_first_mem (n : ℕ) (hn:n%3=0) : (delta k n,0)∈K k := by
  intro j
  by_cases he:j=n
  · subst j
    simp [inLine,coord,delta,hn]
  · simp [inLine,coord,delta,he]

theorem delta_second_mem (n : ℕ) (hn:n%3=1) : (0,delta k n)∈K k := by
  intro j
  by_cases he:j=n
  · subst j
    simp [inLine,coord,delta,hn]
  · simp [inLine,coord,delta,he]

theorem delta_diagonal_mem (n : ℕ) (hn:n%3=2) : (delta k n,delta k n)∈K k := by
  intro j
  by_cases he:j=n
  · subst j
    simp [inLine,coord,delta,hn]
  · simp [inLine,coord,delta,he]

def liftColumns (X Y : V k) (z : V k) : V k := z.1 • X + z.2 • Y

/-- Every endomorphism of the two-generated quotient lifts by choosing
    preimages of its values on the two generators. No finite-presentation
    hypothesis on K is used. -/
theorem end_lifts (f : M k →ₗ[R k] M k) :
    ∃ X Y : V k, (∀ z, q k (liftColumns k X Y z)=f (q k z)) ∧
      (∀ z∈K k, liftColumns k X Y z∈K k) := by
  obtain ⟨X,hX⟩ := (K k).mkQ_surjective (f (q k (e1 k)))
  obtain ⟨Y,hY⟩ := (K k).mkQ_surjective (f (q k (e2 k)))
  have h : ∀ z, q k (liftColumns k X Y z)=f (q k z) := by
    intro z
    calc
      _ = z.1 • f (q k (e1 k)) + z.2 • f (q k (e2 k)) := by
        rw [liftColumns,map_add,map_smul,map_smul,hX,hY]
      _ = f (q k (z.1 • e1 k+z.2 • e2 k)) := by simp
      _ = _ := by rw [← basis_two k z]
  refine ⟨X,Y,h,?_⟩
  intro z hz
  have hq : q k z=0 := (Submodule.Quotient.mk_eq_zero (K k)).mpr hz
  apply (Submodule.Quotient.mk_eq_zero (K k)).mp
  change q k (liftColumns k X Y z)=0
  rw [h,hq,map_zero]

/-- Testing A on the three actual coordinate relations yields only the
    expected three linear equations, sufficient for the quotient. -/
theorem coordinate_equations (X Y : V k)
    (stable : ∀ z∈K k, liftColumns k X Y z∈K k) :
    (∀ n, n%3=0 → coord k X.2 n=0) ∧
    (∀ n, n%3=1 → coord k Y.1 n=0) ∧
    (∀ n, n%3=2 → coord k X.1 n+coord k Y.1 n=coord k X.2 n+coord k Y.2 n) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have h := (stable (delta k n,0) (delta_first_mem k n hn)) n
    have h0 := h.1 hn
    change coord k (delta k n*X.2+0*Y.2) n=0 at h0
    simpa using h0
  · intro n hn
    have h := (stable (0,delta k n) (delta_second_mem k n hn)) n
    have h1 := h.2.1 hn
    change coord k (0*X.1+delta k n*Y.1) n=0 at h1
    simpa using h1
  · intro n hn
    have h := (stable (delta k n,delta k n) (delta_diagonal_mem k n hn)) n
    have h2 := h.2.2 hn
    change coord k (delta k n*X.1+delta k n*Y.1) n=
      coord k (delta k n*X.2+delta k n*Y.2) n at h2
    simpa using h2

theorem tail_diagonal_scalar (X Y : V k)
    (stable : ∀ z∈K k, liftColumns k X Y z∈K k) :
    tail k X.2=0 ∧ tail k Y.1=0 ∧ tail k X.1=tail k Y.2 := by
  obtain ⟨h0,h1,h2⟩ := coordinate_equations k X Y stable
  have hX : tail k X.2=0 := by
    simpa using tail_eq_of_residue k X.2 0 0 (by decide) h0
  have hY : tail k Y.1=0 := by
    simpa using tail_eq_of_residue k Y.1 0 1 (by decide) h1
  have hd := tail_eq_of_residue k (X.1+Y.1) (X.2+Y.2) 2 (by decide) (by simpa using h2)
  exact ⟨hX,hY,by simpa [hX,hY] using hd⟩

/-- At each coordinate the quotient is one-dimensional. The induced scalar
    is explicit, and the common eventual scalar proves it belongs to R. -/
def scalarFunction (X Y : V k) (n : ℕ) : k :=
  if n%3=0 then coord k Y.2 n else
    if n%3=1 then coord k X.1 n else coord k X.1 n-coord k X.2 n

theorem scalar_eventual (X Y : V k)
    (stable : ∀ z∈K k, liftColumns k X Y z∈K k) :
    EventuallyConstant k (scalarFunction k X Y) := by
  obtain ⟨hx,hy,hd⟩ := tail_diagonal_scalar k X Y stable
  obtain ⟨N,hN⟩ := tail_spec k X.1
  obtain ⟨M,hM⟩ := tail_spec k X.2
  obtain ⟨J,hJ⟩ := tail_spec k Y.2
  refine ⟨tail k X.1,N+M+J,?_⟩
  intro n hn
  have hn1 := hN n (by omega)
  have hn2 := hM n (by omega)
  have hn3 := hJ n (by omega)
  simp [scalarFunction,hn1,hn2,hn3,hx,← hd]

def scalar (X Y : V k) (stable : ∀ z∈K k, liftColumns k X Y z∈K k) : R k :=
  ⟨scalarFunction k X Y,scalar_eventual k X Y stable⟩

theorem columns_mod_scalar (X Y : V k)
    (stable : ∀ z∈K k, liftColumns k X Y z∈K k) :
    X-scalar k X Y stable • e1 k∈K k ∧
    Y-scalar k X Y stable • e2 k∈K k := by
  obtain ⟨h0,h1,h2⟩ := coordinate_equations k X Y stable
  constructor
  · intro n
    refine ⟨?_,?_,?_⟩
    · intro hn
      change coord k (X.2-scalar k X Y stable*0) n=0
      simp [h0 n hn]
    · intro hn
      change coord k (X.1-scalar k X Y stable*1) n=0
      have hne : n%3≠0 := by omega
      simp [scalar,scalarFunction,coord,hne,hn]
    · intro hn
      change coord k (X.1-scalar k X Y stable*1) n=
        coord k (X.2-scalar k X Y stable*0) n
      have hne0 : n%3≠0 := by omega
      have hne1 : n%3≠1 := by omega
      simp [scalar,scalarFunction,coord,hne0,hne1]
  · intro n
    refine ⟨?_,?_,?_⟩
    · intro hn
      change coord k (Y.2-scalar k X Y stable*1) n=0
      simp [scalar,scalarFunction,coord,hn]
    · intro hn
      change coord k (Y.1-scalar k X Y stable*0) n=0
      simp [h1 n hn]
    · intro hn
      change coord k (Y.1-scalar k X Y stable*0) n=
        coord k (Y.2-scalar k X Y stable*1) n
      have hne0 : n%3≠0 := by omega
      have hne1 : n%3≠1 := by omega
      simp only [at_sub,at_mul,at_zero,at_one,mul_zero,mul_one,sub_zero]
      change coord k Y.1 n=coord k Y.2 n-scalarFunction k X Y n
      simp only [scalarFunction,if_neg hne0,if_neg hne1]
      linear_combination h2 n hn

/-- Every actual module endomorphism is scalar. The proof uses quotients
    and span of the two original free generators, not finite truncation. -/
theorem all_endomorphisms_scalar (f : M k →ₗ[R k] M k) :
    ∃ r : R k, ∀ m, f m=r • m := by
  obtain ⟨X,Y,hl,stable⟩ := end_lifts k f
  let r := scalar k X Y stable
  obtain ⟨hX,hY⟩ := columns_mod_scalar k X Y stable
  have hX' : q k X=r • q k (e1 k) := by
    have h0 : q k (X-r • e1 k)=0 := (Submodule.Quotient.mk_eq_zero (K k)).mpr hX
    rw [map_sub,map_smul,sub_eq_zero] at h0
    exact h0
  have hY' : q k Y=r • q k (e2 k) := by
    have h0 : q k (Y-r • e2 k)=0 := (Submodule.Quotient.mk_eq_zero (K k)).mpr hY
    rw [map_sub,map_smul,sub_eq_zero] at h0
    exact h0
  refine ⟨r,?_⟩
  intro m
  obtain ⟨z,rfl⟩ := (K k).mkQ_surjective m
  rw [← hl z,liftColumns,map_add,map_smul,map_smul,hX',hY']
  have he1 : z.1 • r • q k (e1 k)=r • z.1 • q k (e1 k) := smul_comm _ _ _
  have he2 : z.2 • r • q k (e2 k)=r • z.2 • q k (e2 k) := smul_comm _ _ _
  rw [he1,he2,← smul_add,← map_smul,← map_smul,← map_add,← basis_two]

end
end IMM28
