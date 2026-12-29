import PrincipalMonicRelation
import Mathlib.Algebra.Polynomial.Roots

namespace PositiveQuadratic
open scoped BigOperators
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace System
variable (F : System (ι := ι) ℚ≥0)

/-- Actual principal power on arbitrary weight, not merely weight one.
Index 0 means x^1, index k+1 means x^(k+2). -/
noncomputable def principalAt (x : BaricSpace ι) : ℕ → BaricSpace ι
  | 0 => x
  | k+1 => F.baricMul (principalAt x k) x

theorem principalAt_one (u : ι → ℚ) (k : ℕ) :
    F.principalAt (1,u) k = F.principal u k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [principalAt,principal,ih]

theorem principalAt_smul (t : ℚ) (x : BaricSpace ι) (k : ℕ) :
    F.principalAt (t • x) k = t^(k+1) • F.principalAt x k := by
  induction k with
  | zero => simp [principalAt]
  | succ k ih =>
    rw [principalAt,ih,baricMul_smul_left,baricMul_smul_right,←mul_smul,
      ←pow_succ,←principalAt]

/-- Full homogeneous train identity in the original positive-power
convention: the highest power is m+1. -/
def PrincipalHomogeneous (m : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ x : BaricSpace ι, F.principalAt x m +
    ∑ k ∈ Finset.range m, (c k*x.1^(m-k)) • F.principalAt x k = 0

theorem homogeneous_of_normalized_nonzero (m : ℕ) (c : ℕ → ℚ)
    (h : F.PrincipalMonicGeneral m c) (x : BaricSpace ι) (hx : x.1≠0) :
    F.principalAt x m +
      ∑ k ∈ Finset.range m,(c k*x.1^(m-k)) • F.principalAt x k = 0 := by
  let t := x.1
  let u : ι → ℚ := fun i=>x.2 i/t
  let y : BaricSpace ι := (1,u)
  have he : x=t • y := by
    apply Prod.ext
    · simp [t,y]
    · funext i
      change x.2 i=t*(x.2 i/t)
      field_simp [t,hx]
  have hh (k : ℕ) : F.principalAt x k=t^(k+1) • F.principal u k := by
    rw [he,F.principalAt_smul,F.principalAt_one]
  have hs := congrArg (fun z : BaricSpace ι=>t^(m+1) • z) (h u)
  simp only [smul_add,Finset.smul_sum,smul_smul,smul_zero] at hs
  rw [hh]
  calc
    _ = t^(m+1) • F.principal u m +
      ∑ k ∈ Finset.range m,(t^(m+1)*c k) • F.principal u k := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [hh,smul_smul]
        have hkm : k≤m := Nat.le_of_lt (Finset.mem_range.mp hk)
        have he' : m-k+(k+1)=m+1 := by omega
        change (c k*t^(m-k)*t^(k+1)) • F.principal u k =
          (t^(m+1)*c k) • F.principal u k
        rw [mul_assoc,←pow_add,he',mul_comm]
    _ = 0 := hs

/-- Along t ↦ (t,u), compute homogeneous powers over the actual
one-variable rational polynomial ring. Evaluation commutes with
all additions and products, since the table has rational constants. -/
abbrev PolyBaric (ι : Type u) := Polynomial ℚ × (ι → Polynomial ℚ)

noncomputable def polyMul (x y : PolyBaric ι) : PolyBaric ι :=
  (x.1*y.1,fun i=>
    (∑ j ∈ F.S.L i, Polynomial.C (F.rational.l i j/2) *
      (x.1*y.2 j+y.1*x.2 j))+
    (∑ p ∈ F.S.Q i, Polynomial.C (F.rational.q i p/2) *
      (x.2 p.1*y.2 p.2+y.2 p.1*x.2 p.2)))

def polyEval (t : ℚ) (z : PolyBaric ι) : BaricSpace ι :=
  (Polynomial.eval t z.1,fun i=>Polynomial.eval t (z.2 i))

theorem polyEval_mul (t : ℚ) (x y : PolyBaric ι) :
    polyEval t (F.polyMul x y)=F.baricMul (polyEval t x) (polyEval t y) := by
  apply Prod.ext
  · simp [polyEval,polyMul,baricMul]
  · funext i
    simp [polyEval,polyMul,baricMul,Polynomial.eval_finsetSum,Polynomial.eval_add,Polynomial.eval_mul]

noncomputable def polyPrincipal (u : ι → ℚ) : ℕ → PolyBaric ι
  | 0 => (Polynomial.X,fun i=>Polynomial.C (u i))
  | k+1 => F.polyMul (polyPrincipal u k) (Polynomial.X,fun i=>Polynomial.C (u i))

theorem polyPrincipal_eval (u : ι → ℚ) (k : ℕ) (t : ℚ) :
    polyEval t (F.polyPrincipal u k)=F.principalAt (t,u) k := by
  induction k with
  | zero => simp [polyPrincipal,polyEval,principalAt,Polynomial.eval_X]
  | succ k ih =>
    rw [polyPrincipal,F.polyEval_mul,ih,principalAt]
    simp [polyEval]

noncomputable def residual (m : ℕ) (c : ℕ → ℚ) (u : ι → ℚ) :
    PolyBaric ι :=
  ((F.polyPrincipal u m).1+
      ∑ k ∈ Finset.range m, Polynomial.C (c k)*Polynomial.X^(m-k)*(F.polyPrincipal u k).1,
    fun i=>(F.polyPrincipal u m).2 i+
      ∑ k ∈ Finset.range m, Polynomial.C (c k)*Polynomial.X^(m-k)*(F.polyPrincipal u k).2 i)

theorem residual_eval (m : ℕ) (c : ℕ → ℚ) (u : ι → ℚ) (t : ℚ) :
    polyEval t (F.residual m c u)=F.principalAt (t,u) m+
      ∑ k ∈ Finset.range m,(c k*t^(m-k)) • F.principalAt (t,u) k := by
  have hp1 (k : ℕ) := congrArg Prod.fst (F.polyPrincipal_eval u k t)
  have hp2 (k : ℕ) (i : ι) := congrArg (fun z : BaricSpace ι=>z.2 i)
    (F.polyPrincipal_eval u k t)
  apply Prod.ext
  · simp only [residual,polyEval,Polynomial.eval_add,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
      Prod.fst_add,Prod.fst_sum,Prod.fst_smul,smul_eq_mul] at *
    simp [hp1]
  · funext i
    simp only [residual,polyEval,Polynomial.eval_add,Polynomial.eval_finsetSum,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,
      Prod.snd_add,Prod.snd_sum,Prod.snd_smul,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul] at *
    simp [hp2]

/-- A polynomial vanishing for every nonzero rational is identically
zero, via the official native finite-roots theorem. -/
theorem poly_zero_nonzero (p : Polynomial ℚ)
    (h : ∀ t : ℚ,t≠0→Polynomial.eval t p=0) : p=0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hi : Set.Infinite ((Set.univ : Set ℚ) \ {0}) :=
    Set.infinite_univ.sdiff (Set.finite_singleton 0)
  apply hi.mono
  intro t ht
  exact h t (by simpa using ht.2)

/-- The missing zero-weight case is supplied by polynomial root
extensionality, not by a hidden continuity or nonzero-weight axiom. -/
theorem normalized_implies_homogeneous (m : ℕ) (c : ℕ → ℚ)
    (h : F.PrincipalMonicGeneral m c) : F.PrincipalHomogeneous m c := by
  intro x
  rcases x with ⟨t,u⟩
  have hv (a : ℚ) (ha : a≠0) : polyEval a (F.residual m c u)=0 := by
    rw [F.residual_eval]
    exact F.homogeneous_of_normalized_nonzero m c h (a,u) ha
  have h1 : (F.residual m c u).1=0 := by
    apply poly_zero_nonzero
    intro a ha
    exact congrArg Prod.fst (hv a ha)
  have h2 (i : ι) : (F.residual m c u).2 i=0 := by
    apply poly_zero_nonzero
    intro a ha
    exact congrArg (fun z : BaricSpace ι=>z.2 i) (hv a ha)
  have hz : polyEval t (F.residual m c u)=0 := by
    apply Prod.ext
    · simp [polyEval,h1]
    · funext i; simp [polyEval,h2]
  rw [F.residual_eval] at hz
  exact hz

theorem homogeneous_implies_normalized (m : ℕ) (c : ℕ → ℚ)
    (h : F.PrincipalHomogeneous m c) : F.PrincipalMonicGeneral m c := by
  intro u
  simpa [PrincipalHomogeneous,principalAt_one] using h (1,u)

theorem homogeneous_principal_iff_plenary :
    (∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,F.PrincipalHomogeneous m c) ↔
      (∃ m : ℕ,0<m ∧ ∃ c : ℕ → ℚ,F.PlenaryMonic m c) := by
  rw [←F.normalized_principal_iff_plenary]
  constructor
  · rintro ⟨m,hm,c,h⟩
    exact ⟨m,hm,c,F.homogeneous_implies_normalized m c h⟩
  · rintro ⟨m,hm,c,h⟩
    exact ⟨m,hm,c,F.normalized_implies_homogeneous m c h⟩

theorem homogeneous_rank_plenary_degree_bound (m : ℕ) (hm : 0<m)
    (c : ℕ → ℚ) (h : F.PrincipalHomogeneous m c) :
    ∀ k i,(F.rational.coordinates k i).totalDegree ≤
      2^(min (Fintype.card ι-1) (m-1)) :=
  F.principal_rank_plenary_degree_bound m hm c (F.homogeneous_implies_normalized m c h)

#print axioms normalized_implies_homogeneous
#print axioms homogeneous_principal_iff_plenary
#print axioms homogeneous_rank_plenary_degree_bound
end System
end PositiveQuadratic
