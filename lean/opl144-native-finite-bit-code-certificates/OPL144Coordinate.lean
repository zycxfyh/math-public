import OPL144RankAudit
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Free

namespace OPL144
open Module Submodule
noncomputable section

abbrev Index8 := Fin 4 ⊕ Fin 4
abbrev Ground := Index8 → F
variable {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
variable {U V : Submodule F K}

/-- Separate coordinate blocks, then use the two chosen native bases. -/
def blockEquiv (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) :
    Ground ≃ₗ[F] U × V :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) F F).trans
    (u.equivFun.symm.prodCongr v.equivFun.symm)

def blockMap (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) :
    Ground →ₗ[F] K × K :=
  (U.subtype.prodMap V.subtype).comp (blockEquiv u v).toLinearMap

theorem blockMap_fst (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) (x : Ground) :
    (blockMap u v x).1 = (u.equivFun.symm (fun i => x (Sum.inl i)) : K) := rfl

theorem blockMap_snd (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) (x : Ground) :
    (blockMap u v x).2 = (v.equivFun.symm (fun i => x (Sum.inr i)) : K) := rfl

theorem blockMap_injective (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) :
    Function.Injective (blockMap u v) := by
  intro x y he
  apply (blockEquiv u v).injective
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg Prod.fst he
  · apply Subtype.ext
    exact congrArg Prod.snd he

theorem blockMap_mem_prod (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) (x : Ground) :
    blockMap u v x ∈ U.prod V := by
  exact ⟨(blockEquiv u v x).1.property,(blockEquiv u v x).2.property⟩

theorem blockMap_first_zero (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) (x : Ground) :
    (blockMap u v x).1 = 0 ↔ ∀ i, x (Sum.inl i)=0 := by
  rw [blockMap_fst]
  constructor
  · intro h
    have h' : u.equivFun.symm (fun i => x (Sum.inl i)) = 0 := Subtype.ext h
    have hz := u.equivFun.symm.injective (h'.trans (map_zero u.equivFun.symm).symm)
    exact fun i => congrFun hz i
  · intro h
    have hz : (fun i => x (Sum.inl i)) = 0 := funext h
    simp [hz]

theorem blockMap_second_zero (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V) (x : Ground) :
    (blockMap u v x).2 = 0 ↔ ∀ i, x (Sum.inr i)=0 := by
  rw [blockMap_snd]
  constructor
  · intro h
    have h' : v.equivFun.symm (fun i => x (Sum.inr i)) = 0 := Subtype.ext h
    have hz := v.equivFun.symm.injective (h'.trans (map_zero v.equivFun.symm).symm)
    exact fun i => congrFun hz i
  · intro h
    have hz : (fun i => x (Sum.inr i)) = 0 := funext h
    simp [hz]

def leftZero (X : Submodule F Ground) : Prop :=
  ∀ x ∈ X, ∀ i, x (Sum.inl i)=0

def rightZero (X : Submodule F Ground) : Prop :=
  ∀ x ∈ X, ∀ i, x (Sum.inr i)=0

def coordinateRank (X : Submodule F Ground) : Nat :=
  by classical exact (if leftZero X then 0 else 1) + (if rightZero X then 0 else 1)


def leftProjection : Ground →ₗ[F] (Fin 4 → F) where
  toFun x i := x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rightProjection : Ground →ₗ[F] (Fin 4 → F) where
  toFun x i := x (Sum.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leftZero_iff_finrank (X : Submodule F Ground) :
    leftZero X ↔ finrank F (X.map leftProjection) = 0 := by
  rw [Submodule.finrank_eq_zero]
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    have he : leftProjection x = 0 := funext (h x hx)
    simp [he]
  · intro h x hx i
    have hm : leftProjection x ∈ X.map leftProjection :=
      Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    rw [h] at hm
    have he : leftProjection x = 0 := by simpa using hm
    exact congrFun he i

theorem rightZero_iff_finrank (X : Submodule F Ground) :
    rightZero X ↔ finrank F (X.map rightProjection) = 0 := by
  rw [Submodule.finrank_eq_zero]
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    have he : rightProjection x = 0 := funext (h x hx)
    simp [he]
  · intro h x hx i
    have hm : rightProjection x ∈ X.map rightProjection :=
      Submodule.mem_map.mpr ⟨x,hx,rfl⟩
    rw [h] at hm
    have he : rightProjection x = 0 := by simpa using hm
    exact congrFun he i

/-- The indicators are literally uniform rank-one q-matroid ranks
    min(1, dim_F projection), not the unrestricted projection dimensions. -/
theorem coordinateRank_uniform (X : Submodule F Ground) :
    coordinateRank X = min 1 (finrank F (X.map leftProjection)) +
      min 1 (finrank F (X.map rightProjection)) := by
  classical
  rw [coordinateRank,leftZero_iff_finrank,rightZero_iff_finrank]
  split <;> split <;> omega

def coordinateValues (W : Submodule F Ground) : Set Nat :=
  {r | ∃ X : Submodule F Ground, X ≤ W ∧
    r = finrank F W - finrank F X + coordinateRank X}

theorem mapped_projectionRank (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (X : Submodule F Ground) :
    projectionRank (X.map (blockMap u v)) = coordinateRank X := by
  classical
  have hl : firstZero (X.map (blockMap u v)) ↔ leftZero X := by
    constructor
    · intro h x hx
      exact (blockMap_first_zero u v x).mp (h _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
    · intro h z hz
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
      exact (blockMap_first_zero u v x).mpr (h x hx)
  have hr : secondZero (X.map (blockMap u v)) ↔ rightZero X := by
    constructor
    · intro h x hx
      exact (blockMap_second_zero u v x).mp (h _ (Submodule.mem_map_of_mem hx))
    · intro h z hz
      obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
      exact (blockMap_second_zero u v x).mpr (h x hx)
  simp only [projectionRank,coordinateRank,hl,hr]

theorem mapped_finrank (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (X : Submodule F Ground) :
    finrank F X = finrank F (X.map (blockMap u v)) :=
  (Submodule.equivMapOfInjective (blockMap u v) (blockMap_injective u v) X).finrank_eq

theorem mapped_le_prod (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (W : Submodule F Ground) : W.map (blockMap u v) ≤ U.prod V := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
  exact blockMap_mem_prod u v x

theorem coordinate_values_eq (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (W : Submodule F Ground) :
    coordinateValues W = sumRankValues (W.map (blockMap u v)) := by
  ext r
  constructor
  · rintro ⟨X,hX,hr⟩
    refine ⟨X.map (blockMap u v),Submodule.map_mono hX,?_⟩
    rw [← mapped_finrank u v W,← mapped_finrank u v X,mapped_projectionRank]
    exact hr
  · rintro ⟨Z,hZ,hr⟩
    let X := Z.comap (blockMap u v)
    have hX : X ≤ W := by
      intro x hx
      obtain ⟨y,hy,hey⟩ := Submodule.mem_map.mp (hZ hx)
      have e := blockMap_injective u v hey
      rw [← e]
      exact hy
    have he : X.map (blockMap u v) = Z := by
      apply le_antisymm
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
        exact hx
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp (hZ hz)
        exact Submodule.mem_map.mpr ⟨x,hz,rfl⟩
    refine ⟨X,hX,?_⟩
    rw [mapped_finrank u v W,mapped_finrank u v X,← mapped_projectionRank u v X,he]
    exact hr

theorem coordinate_span_rank (u : Basis (Fin 4) F U) (v : Basis (Fin 4) F V)
    (hI : CrossInjective U V) (W : Submodule F Ground) :
    IsLeast (coordinateValues W) (finrank K (extendedSpan (W.map (blockMap u v)))) := by
  rw [coordinate_values_eq u v W]
  exact original_sum_rank_min hI _ (mapped_le_prod u v W)

end
end OPL144
