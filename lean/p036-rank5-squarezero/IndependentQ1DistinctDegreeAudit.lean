import RankFiveQ1DistinctDegree
import RankFiveQ1AnyFieldDegree
import Mathlib.Data.Rat.Defs

noncomputable section
namespace IndependentQ1DistinctDegreeAudit
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveExtension RankFiveQ1Degree RankFivePlenaryDegree MvPolynomial
open RankFiveQ1DistinctDegree RankFiveQ1DistinctWordTheorem
def d:Data ℚ ℚ where
  a:=1
  ε:=0
  d0:=0
  v:=1
  w0:=0
  A:=0
  B:=0
def m:Mul ℚ (Space ℚ ℚ):=formulaMul d

/-- Genuine 3-dimensional monogenic example over an infinite field,
with two distinct admissible tail quadratics (exceptional sum-one and
ordinary sum-two), rather than a vacuous implication. -/
theorem generated : Generated m := by
  intro S he hs
  have hn:m e e-e=n:=by ext <;> norm_num [m,formulaMul,formula,d,e,n]
  have hm:m e n=wIn (1:ℚ):=by ext <;> norm_num [m,formulaMul,formula,d,e,n,wIn]
  have hN:n∈S:=hn ▸ S.sub_mem (hs _ he _ he) he
  have hW:wIn (1:ℚ)∈S:=hm ▸ hs _ he _ hN
  apply top_unique
  intro x _
  have hx:x.2.2 • (wIn (K:=ℚ) (1:ℚ))=wIn (K:=ℚ) x.2.2:=by ext <;> simp [wIn,smul_eq_mul]
  rw [RankFiveAmbientCoordinates.decomposition x,←hx]
  exact S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hN)) (S.smul_mem _ hW)

theorem rank : RankAtMostFive m weight := by
  refine ⟨3,by decide,fun i=>if i=2 then -1 else 0,?_⟩
  intro x
  simp only [Finset.sum_range_succ]
  ext <;> simp [m,formulaMul,formula,d,weight,pp_succ,smul_eq_mul] <;> ring

theorem cubic (c:ℚ):CubicRelation d (-c) 0 0:=by
  intro β w
  ext <;> norm_num [d,stepL,RankFiveBlockModel.step,baseY,defect,defectY,col,D,alpha,smul_eq_mul]

theorem exceptional_positive:∀l:List Bool,3≤l.count true→RankFiveQ1DoubleWord.word d.A d.B l d.w0=0:=
  (original_distinct_words m d (formulaMul_table d) generated rank (by norm_num)
    (-1) 0 0 1 0 (cubic 1) (by norm_num [d]) (by norm_num [d]) (by norm_num)).2

theorem generic_positive:∀l:List Bool,4≤l.count true→RankFiveQ1DoubleWord.word d.A d.B l=0:=
  (original_distinct_words m d (formulaMul_table d) generated rank (by norm_num)
    (-2) 0 0 2 0 (cubic 2) (by norm_num [d]) (by norm_num [d]) (by norm_num)).1

/-- A changed constant coefficient fails the actual original vector
identity at the generating element. -/
theorem wrong_constant : ¬CubicRelation d (-1) 0 1:=by
  intro h
  have hh:=congrArg Prod.fst (h 0 0)
  norm_num [d,stepL,RankFiveBlockModel.step,baseY,defect,defectY,col,D,alpha,smul_eq_mul] at hh

#check @original_distinct_degree_four
#check @original_distinct_words
#check @RankFiveQ1DistinctWordTheorem.normalized_words
#check @RankFiveQ1DistinctSeedWords.seed_three_runs
#check @RankFiveQ1DistinctExceptional.nonzero_root_square
#check @RankFiveQ1DistinctSeedBranches.seed_branches
#check @RankFiveQ1DistinctGlobalWords.distinct_full_four_words
#check @RankFiveQ1DistinctNilPart.power_split
#check @RankFiveQ1DistinctTail.source_coefficients
#print axioms RankFiveQ1FullCoefficient.cubic_coefficient
#print axioms RankFiveQ1GeneralizedProjection.construct
#print axioms RankFiveQ1DistinctOneA.one_A_into_kernel
#print axioms RankFiveQ1RestrictedAlternating.restricted_alternating
#print axioms RankFiveQ1ThreeContinuation.three_gate
#print axioms RankFiveQ1GeneralizedRestrictedPair.restrictedPair
#print axioms RankFiveQ1FullBlocks.full_blocks
#print axioms RankFiveQ1DistinctGlobalWords.distinct_full_four_words
#print axioms RankFiveQ1DistinctNilPart.nil_part
#print axioms RankFiveQ1DistinctNilPart.power_split
#print axioms RankFiveQ1DistinctTail.source_coefficients
#print axioms RankFiveQ1DistinctTail.nil_seed
#print axioms RankFiveQ1DistinctSeedAlgebra.seed_diagonal
#print axioms RankFiveQ1DistinctSeedAlgebra.nonzero_sum_projectors
#print axioms RankFiveQ1DistinctExceptional.nonzero_root_square
#print axioms RankFiveQ1DistinctSeedBranches.seed_branches
#print axioms RankFiveQ1DistinctSeedWords.seed_three_runs
#print axioms RankFiveQ1DistinctWordTheorem.normalized_words
#print axioms original_distinct_words
#print axioms coord_bound_four
#print axioms original_distinct_degree_four
#print axioms exceptional_positive
#print axioms generic_positive
#print axioms wrong_constant
end IndependentQ1DistinctDegreeAudit
