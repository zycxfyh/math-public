/- UNCOMPILED: choose n independent active matrix rows by native rank/basis APIs,
not a new LP solver. -/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Rat.Cast.Order

namespace OPL168
open Matrix

theorem select_nonsingular_rows {J : Type*} [Fintype J] [DecidableEq J] {n : ℕ}
    (A : Matrix J (Fin n) ℤ)
    (h : ∀ d : Fin n → ℚ, (A.map fun a : ℤ => (a : ℚ)) *ᵥ d = 0 → d = 0) :
    ∃ r : Fin n → J, (A.submatrix r id).det ≠ 0 := by
  classical
  let M : Matrix J (Fin n) ℚ := A.map fun a : ℤ => (a : ℚ)
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    ext d
    simp only [LinearMap.mem_ker,Submodule.mem_bot,Matrix.mulVecLin_apply]
    exact ⟨h d,fun hd => by rw [hd,mulVec_zero]⟩
  have hrank : M.rank = n := by
    have hr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker] at hr
    simpa [Matrix.rank] using hr
  have hspan : Module.finrank ℚ (Submodule.span ℚ (Set.range M.row)) = n := by
    rw [← Matrix.rank_eq_finrank_span_row,hrank]
  obtain ⟨f,hf,hsp,hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range M.row)
  -- Reindex only the basis-index type, not the original rows or coordinates.
  let e : Fin n ≃ Fin (Module.finrank ℚ (Submodule.span ℚ (Set.range M.row))) :=
    finCongr hspan.symm
  have hf' : ∀ i : Fin n, f (e i) ∈ Set.range M.row := fun i => hf (e i)
  choose r hr using hf'
  have hli' : LinearIndependent ℚ (fun i : Fin n => f (e i)) := hli.comp e e.injective
  let B : Matrix (Fin n) (Fin n) ℤ := A.submatrix r id
  have hrow : (B.map fun a : ℤ => (a : ℚ)).row = fun i : Fin n => f (e i) := by
    funext i
    exact hr i
  have hliB : LinearIndependent ℚ (B.map fun a : ℤ => (a : ℚ)).row := by rw [hrow]; exact hli'
  have hu : IsUnit (B.map fun a : ℤ => (a : ℚ)) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hliB
  have hdet : (B.map fun a : ℤ => (a : ℚ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  refine ⟨r,?_⟩
  intro hz
  change B.det = 0 at hz
  apply hdet
  rw [← Int.cast_det,hz,Int.cast_zero]

end OPL168
