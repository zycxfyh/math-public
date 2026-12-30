/- Candidate native transport from literal free coordinate modules over
TrivSqZeroExt to the exact linear slice. No full A-infinity structure asserted. -/
import P032RadicalRank
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace P032
open scoped BigOperators
variable (K : Type*) [Field K]
abbrev R (e : ℕ) := TrivSqZeroExt K (Fin e → K)
abbrev Native (e n : ℕ) := Fin n → R K e
abbrev Coeff (e p q : ℕ) := Fin q → Fin p → Fin e → K

def toSlice {e n : ℕ} (x : Native K e n) : FreeSlice K e n :=
  (fun i=>(x i).fst,fun ij=>(x ij.2).snd ij.1)

def ofSlice {e n : ℕ} (x : FreeSlice K e n) : Native K e n :=
  fun i=>TrivSqZeroExt.inl (x.1 i)+TrivSqZeroExt.inr (fun j=>x.2 (j,i))

@[simp] theorem of_toSlice {e n : ℕ} (x : Native K e n) :
    ofSlice K (toSlice K x)=x := by
  funext i
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq (x i)

@[simp] theorem to_ofSlice {e n : ℕ} (x : FreeSlice K e n) :
    toSlice K (ofSlice K x)=x := by
  apply Prod.ext <;> funext i <;> simp [toSlice,ofSlice]

@[simp] theorem toSlice_zero {e n : ℕ} :
    toSlice K (0:Native K e n)=0 := rfl

theorem toSlice_injective {e n : ℕ} : Function.Injective (toSlice K (e:=e) (n:=n)) :=
  Function.LeftInverse.injective (of_toSlice K)

/-- A genuine free-module coordinate matrix with every entry inr(radical).
The input multiplication uses the ordinary ring of TrivSqZeroExt. -/
def matrixDiff {e p q : ℕ} (C : Coeff K e p q) (x : Native K e p) : Native K e q :=
  fun i=>∑ j, x j * TrivSqZeroExt.inr (C i j)

/-- Residue-to-radical differential extracted directly from the matrix. -/
def reduced {e p q : ℕ} (C : Coeff K e p q) : Top K p →ₗ[K] Rad K e q where
  toFun x ij := ∑ j,x j*C ij.2 j ij.1
  map_add' x y := by
    funext ij
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext ij
    simp [Finset.mul_sum,mul_assoc]

theorem mul_radical {e : ℕ} (x : R K e) (c : Fin e → K) :
    x*TrivSqZeroExt.inr c=TrivSqZeroExt.inr (x.fst • c) := by
  calc
    _ = (TrivSqZeroExt.inl x.fst+TrivSqZeroExt.inr x.snd)*TrivSqZeroExt.inr c := by
      rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq]
    _ = _ := by rw [add_mul,TrivSqZeroExt.inl_mul_inr,TrivSqZeroExt.inr_mul_inr,add_zero]

theorem matrixDiff_toSlice {e p q : ℕ} (C : Coeff K e p q) (x : Native K e p) :
    toSlice K (matrixDiff K C x)=diff K (reduced K C) (toSlice K x) := by
  have he (i : Fin q) : matrixDiff K C x i =
      TrivSqZeroExt.inr (∑ j, (x j).fst • C i j) := by
    simp only [matrixDiff,mul_radical,TrivSqZeroExt.inr_sum]
  apply Prod.ext
  · funext i
    change (matrixDiff K C x i).fst=0
    rw [he]
    rfl
  · funext ij
    change (matrixDiff K C x ij.2).snd ij.1=_
    rw [he]
    simp [diff,reduced,toSlice,Finset.sum_apply]

/-- Native exactness is an ordinary equality of the actual kernel and
image of the two radical-entry matrix maps, pointwise on free modules. -/
def ExactMatrix {e p q r : ℕ} (C : Coeff K e p q) (U : Coeff K e r p) : Prop :=
  ∀ x : Native K e p, matrixDiff K C x=0 ↔
    ∃ y : Native K e r, matrixDiff K U y=x

theorem exactMatrix_iff {e p q r : ℕ} (C : Coeff K e p q) (U : Coeff K e r p) :
    ExactMatrix K C U ↔ ExactSlice K (reduced K C) (reduced K U) := by
  constructor
  · intro h x
    constructor
    · intro hx
      have hh : matrixDiff K C (ofSlice K x)=0 := by
        apply toSlice_injective K
        rw [matrixDiff_toSlice,to_ofSlice,toSlice_zero,hx]
      obtain ⟨y,hy⟩ := (h (ofSlice K x)).mp hh
      refine ⟨toSlice K y,?_⟩
      rw [←matrixDiff_toSlice,hy,to_ofSlice]
    · rintro ⟨y,hy⟩
      have hh : matrixDiff K U (ofSlice K y)=ofSlice K x := by
        apply toSlice_injective K
        rw [matrixDiff_toSlice,to_ofSlice,to_ofSlice,hy]
      have hz := (h (ofSlice K x)).mpr ⟨ofSlice K y,hh⟩
      have hr := congrArg (toSlice K) hz
      rw [matrixDiff_toSlice,to_ofSlice,toSlice_zero] at hr
      exact hr
  · intro h x
    constructor
    · intro hx
      have hh : diff K (reduced K C) (toSlice K x)=0 := by
        rw [←matrixDiff_toSlice,hx,toSlice_zero]
      obtain ⟨y,hy⟩ := (h (toSlice K x)).mp hh
      refine ⟨ofSlice K y,?_⟩
      apply toSlice_injective K
      rw [matrixDiff_toSlice,to_ofSlice,hy]
    · rintro ⟨y,hy⟩
      apply toSlice_injective K
      rw [matrixDiff_toSlice,toSlice_zero]
      apply (h (toSlice K x)).mpr
      exact ⟨toSlice K y,by rw [←matrixDiff_toSlice,hy]⟩

theorem matrix_rank_recurrence {e p q r s : ℕ} (C : Coeff K e p q)
    (U : Coeff K e r p) (L : Coeff K e q s)
    (h : ExactMatrix K C U) (h' : ExactMatrix K L C) : p=e*q :=
  exact_rank_recurrence K (reduced K C) (reduced K U) (reduced K L)
    ((exactMatrix_iff K C U).mp h) ((exactMatrix_iff K L C).mp h')

theorem matrix_strict_rank_bound {e p q r v w : ℕ}
    (C : Coeff K e p q) (U : Coeff K e r p) (h : ExactMatrix K C U)
    (J : Top K v →ₗ[K] Top K p) (hj : Function.Injective J)
    (B : Rad K e w →ₗ[K] Rad K e q) (G : Top K v →ₗ[K] Rad K e w)
    (hfac : (reduced K C).comp J=B.comp G) : v≤e*w :=
  strict_rank_bound K (reduced K C) (reduced K U) ((exactMatrix_iff K C U).mp h) J hj B G hfac

#print axioms matrixDiff_toSlice
#print axioms exactMatrix_iff
#print axioms matrix_rank_recurrence
#print axioms matrix_strict_rank_bound
end P032

