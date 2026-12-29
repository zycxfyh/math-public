import RankFiveQ1SemisimpleAmbient
import IndependentQ1DistinctDegreeAudit
import RankFiveQ1RepeatedBranchControls

noncomputable section
namespace IndependentQ1SemisimpleThreeAudit
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveExtension RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord
open RankFiveQ1SemisimpleDegree RankFiveQ1SemisimpleAmbient
open RankFiveQ1RepeatedBranchControls

theorem generic_positive:
    (∀l:List Bool,3≤l.count true→word IndependentQ1DistinctDegreeAudit.d.A IndependentQ1DistinctDegreeAudit.d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word IndependentQ1DistinctDegreeAudit.d.A IndependentQ1DistinctDegreeAudit.d.B l IndependentQ1DistinctDegreeAudit.d.w0=0):=by
  open IndependentQ1DistinctDegreeAudit in
  exact original_words m d (formulaMul_table d) generated rank (by norm_num)
    (-2) 0 0 2 0 (cubic 2) (by norm_num [IndependentQ1DistinctDegreeAudit.d]) (by norm_num [IndependentQ1DistinctDegreeAudit.d]) (by norm_num)
    (by intro x; simp [IndependentQ1DistinctDegreeAudit.d,quad_apply])

theorem half_cubic:CubicRelation (d (1/2) (1/2)) (-1) (1/4) 0:=by
  intro β w
  ext <;> simp [d,stepL,RankFiveBlockModel.step,baseY,defect,defectY,col,D,alpha,
    LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul] <;> ring

theorem half_exceptional_positive:
    (∀l:List Bool,3≤l.count true→word (d (1/2) (1/2)).A (d (1/2) (1/2)).B l=0) ∧
    (∀l:List Bool,2≤l.count true→word (d (1/2) (1/2)).A (d (1/2) (1/2)).B l (d (1/2) (1/2)).w0=0):=by
  exact original_words (m (1/2) (1/2)) (d (1/2) (1/2)) (formulaMul_table _)
    (generated _ _) (rank _ _) (by norm_num) (-1) (1/4) 0 (1/2) 0 half_cubic
    (by norm_num [d]) (by norm_num [d]) (by norm_num)
    (by intro x; simp [d,quad_apply,LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul] <;> ring)

def jordan : Module.End ℚ (ℚ×ℚ) where
  toFun x := (x.1+x.2,x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring

/-- A distinct-root Jordan extension satisfies the old squared tail
but not the new unsquared tail. A spectral guard control, not a train
algebra witness. -/
theorem squared_tail_only:
    (∀x,quad jordan (-1) 0 (quad jordan (-1) 0 x)=0) ∧
    ¬(∀x,quad jordan (-1) 0 x=0):=by
  constructor
  · intro x
    ext <;> simp [quad_apply,jordan] <;> ring
  · intro h
    have hp:=congrArg Prod.fst (h (0,1))
    norm_num [quad_apply,jordan] at hp

#check @ambient_semisimple_degree_three
#check @original_semisimple_degree_three
#check @original_words
#check @RankFiveQ1SemisimpleWords.normalized
#print axioms RankFiveQ1SemisimpleCore.core
#print axioms RankFiveQ1SemisimpleCore.cube_zero
#print axioms RankFiveQ1SemisimpleSeed.exceptional_root
#print axioms RankFiveQ1SemisimpleSeed.source_square
#print axioms RankFiveQ1SemisimpleWords.normalized
#print axioms original_words
#print axioms coord_bound_three
#print axioms original_semisimple_degree_three
#print axioms ambient_semisimple_degree_three
#print axioms generic_positive
#print axioms half_cubic
#print axioms half_exceptional_positive
#print axioms squared_tail_only
end IndependentQ1SemisimpleThreeAudit