import OPL144Coordinate
import Mathlib.LinearAlgebra.Matrix.Rank

namespace OPL144
open Module Submodule Matrix
noncomputable section
variable {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
variable {U V : Submodule F K}

/-- Native two-coordinate identification, not a custom matrix rank. -/
def planeEquiv : (Fin 2 → K) ≃ₗ[K] K × K where
  toFun x := (x 0,x 1)
  invFun p i := if i=0 then p.1 else p.2
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- G has exactly two rows and the eight columns induced by the two bases. -/
def blockGenerator (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) :
    Matrix (Fin 2) Index8 K :=
  fun i j => (planeEquiv.symm (blockMap u v (Pi.single j 1))) i

theorem ground_expansion (x : Ground) :
    (∑ j : Index8, x j • (Pi.single j 1 : Ground)) = x := by
  classical
  funext i
  simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- Each actual column in GYᵀ is the image of the corresponding row of Y. -/
theorem generator_column (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    {m : Type*} (Y : Matrix m Index8 F) (r : m) :
    planeEquiv ((blockGenerator u v * (Y.transpose.map (algebraMap F K))).col r) =
      blockMap u v (Y.row r) := by
  classical
  let x : Ground := Y.row r
  have hex := congrArg (blockMap u v) (ground_expansion x)
  rw [map_sum] at hex
  simp only [map_smul] at hex
  have hfst := congrArg (LinearMap.fst F K K) hex
  have hsnd := congrArg (LinearMap.snd F K K) hex
  rw [map_sum] at hfst hsnd
  simp only [map_smul] at hfst hsnd
  change (∑ j : Index8, x j • (blockMap u v (Pi.single j 1)).1) =
    (blockMap u v x).1 at hfst
  change (∑ j : Index8, x j • (blockMap u v (Pi.single j 1)).2) =
    (blockMap u v x).2 at hsnd
  apply Prod.ext
  · change (blockGenerator u v * (Y.transpose.map (algebraMap F K))) 0 r =
      (blockMap u v x).1
    rw [Matrix.mul_apply,← hfst]
    apply Finset.sum_congr rfl
    intro j _
    simp [blockGenerator,planeEquiv,x,Algebra.smul_def,mul_comm]
  · change (blockGenerator u v * (Y.transpose.map (algebraMap F K))) 1 r =
      (blockMap u v x).2
    rw [Matrix.mul_apply,← hsnd]
    apply Finset.sum_congr rfl
    intro j _
    simp [blockGenerator,planeEquiv,x,Algebra.smul_def,mul_comm]

/-- Scalar extension of the image of the F-row-span agrees with
    the K-span of the images of the actual row generators. -/
theorem span_mapped_rows (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    {m : Type*} (Y : Matrix m Index8 F) :
    extendedSpan ((Submodule.span F (Set.range Y.row)).map (blockMap u v)) =
      Submodule.span K (Set.range (fun r => blockMap u v (Y.row r))) := by
  let T : Submodule K (K × K) :=
    Submodule.span K (Set.range (fun r => blockMap u v (Y.row r)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    have hW : Submodule.span F (Set.range Y.row) ≤
        (T.restrictScalars F).comap (blockMap u v) := by
      apply Submodule.span_le.mpr
      rintro x ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r,rfl⟩
    exact hW hx
  · apply Submodule.span_le.mpr
    rintro z ⟨r,rfl⟩
    exact Submodule.subset_span (Submodule.mem_map.mpr
      ⟨Y.row r,Submodule.subset_span ⟨r,rfl⟩,rfl⟩)

theorem block_matrix_rank (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    {m : Type*} (Y : Matrix m Index8 F) :
    (blockGenerator u v * (Y.transpose.map (algebraMap F K))).rank =
      finrank K (extendedSpan ((Submodule.span F (Set.range Y.row)).map (blockMap u v))) := by
  let A := blockGenerator u v * (Y.transpose.map (algebraMap F K))
  let L := Submodule.span K (Set.range A.col)
  have hm : L.map planeEquiv.toLinearMap =
      Submodule.span K (Set.range (fun r => blockMap u v (Y.row r))) := by
    change (Submodule.span K (Set.range A.col)).map planeEquiv.toLinearMap = _
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x,⟨r,rfl⟩,rfl⟩
      exact ⟨r,(generator_column u v Y r).symm⟩
    · rintro ⟨r,rfl⟩
      exact ⟨A.col r,⟨r,rfl⟩,generator_column u v Y r⟩
  change A.rank = _
  rw [← Matrix.finrank_span_range_col,span_mapped_rows u v Y,← hm]
  exact (Submodule.equivMapOfInjective planeEquiv.toLinearMap planeEquiv.injective L).finrank_eq

/-- The exact rank of the native matrix product equals the direct-sum
    minimum, for every generating row matrix with eight columns. -/
theorem block_matrix_represents (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (hI : CrossInjective U V) {m : Type*} (Y : Matrix m Index8 F) :
    IsLeast (coordinateValues (Submodule.span F (Set.range Y.row)))
      (blockGenerator u v * (Y.transpose.map (algebraMap F K))).rank := by
  rw [block_matrix_rank u v Y]
  exact coordinate_span_rank u v hI _

end
end OPL144
