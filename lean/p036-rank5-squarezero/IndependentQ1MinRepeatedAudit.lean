import RankFiveQ1MinRepeatedAmbient
import RankFiveQ1SharpFourLineLower

noncomputable section
namespace IndependentQ1MinRepeatedAudit
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveExtension RankFiveQ1DoubleWord RankFiveQ1RepeatedFour
open RankFiveInvariantTransfer RankFiveQ1MinRepeatedDegree RankFiveQ1MinRepeatedAmbient

variable {K:Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Genuine three-dimensional monogenic controls over algebraically closed fields of characteristic zero. -/
def d (ε b:K):Data K K where
  a:=1
  ε:=ε
  d0:=0
  v:=1
  w0:=0
  A:=0
  B:=b • 1
def m (ε b:K):Mul K (Space K K):=formulaMul (d ε b)

theorem generated(ε b:K):Generated (m ε b) := by
  intro S he hs
  have hn:m ε b e e-e=n:=by ext <;> norm_num [m,formulaMul,formula,d,e,n]
  have hm:m ε b e n-ε • n=wIn (1:K):=by ext <;> norm_num [m,formulaMul,formula,d,e,n,wIn,smul_eq_mul]
  have hN:n∈S:=hn ▸ S.sub_mem (hs _ he _ he) he
  have hW:wIn (1:K)∈S:=hm ▸ S.sub_mem (hs _ he _ hN) (S.smul_mem _ hN)
  apply top_unique
  intro x _
  have hx:x.2.2 • (wIn (K:=K) (1:K))=wIn (K:=K) x.2.2:=by ext <;> simp [wIn,smul_eq_mul]
  rw [RankFiveAmbientCoordinates.decomposition x,←hx]
  exact S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hN)) (S.smul_mem _ hW)

def q2(ε b:K):K:=-(ε+2*b)
def q1(ε b:K):K:=b*b+2*ε*b
def q0(ε b:K):K:= -ε*b*b

theorem cubic (ε b:K):CubicRelation (d ε b) (q2 ε b) (q1 ε b) (q0 ε b):=by
  intro β w
  ext <;> simp [d,stepL,RankFiveBlockModel.step,baseY,defect,defectY,col,D,alpha,q2,q1,q0,
    LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul] <;> ring

theorem rank (ε b:K):RankAtMostFive (m ε b) weight := by
  refine ⟨4,by decide,fun i=>if i=3 then q2 ε b-1 else if i=2 then q1 ε b-q2 ε b else
    if i=1 then q0 ε b-q1 ε b else -q0 ε b,?_⟩
  intro x
  simp only [Finset.sum_range_succ]
  ext <;> simp [m,formulaMul,formula,d,weight,pp_succ,smul_eq_mul,q2,q1,q0,
    LinearMap.smul_apply,Module.End.one_apply] <;> ring


theorem repeated_positive (ε b:K):
    (∀l:List Bool,3≤l.count true→word (d ε b).A (d ε b).B l=0) ∧
    (∀l:List Bool,2≤l.count true→word (d ε b).A (d ε b).B l (d ε b).w0=0):=by
  have h1:(q2 ε b)+(d ε b).ε=-(2*b):=by simp [q2,d] <;> ring
  have h2:(q1 ε b)+(d ε b).ε*(q2 ε b+(d ε b).ε)=b*b:=by simp [q1,q2,d] <;> ring
  exact original_repeated_words (m ε b) (d ε b) (formulaMul_table _)
    (generated ε b) (rank ε b) (by norm_num) (by norm_num) (by simp)
    (q2 ε b) (q1 ε b) (q0 ε b) b (cubic ε b) h1 h2

theorem central_positive:
    (∀l:List Bool,2≤l.count true→word (d (1/2:K) (1/2)).A (d (1/2:K) (1/2)).B l (d (1/2:K) (1/2)).w0=0):=
  (repeated_positive (1/2:K) (1/2)).2

theorem scaled_d0_positive:
    (∀l:List Bool,2≤l.count true→word (d (0:K) (1/2)).A (d (0:K) (1/2)).B l (d (0:K) (1/2)).w0=0):=
  (repeated_positive (0:K) (1/2)).2

#check @RankFiveQ1MinRepeatedAmbient.ambient_repeated_degree_three
#check @RankFiveQ1MinRepeatedDegree.original_repeated_degree_three
#check @RankFiveQ1MinRepeated.normalized_repeated_three
#check @RankFiveQ1MinCentral.dim_positive
#check @RankFiveQ1MinD0.dim_d0
#check @RankFiveQ1SharpFourLineLower.no_cubic_any_basis
#print axioms RankFiveQ1MinProbe.triangular
#print axioms RankFiveQ1MinProbe.quotient_nonzero
#print axioms RankFiveQ1MinFlag.length_nil
#print axioms RankFiveQ1MinCentral.dim_positive
#print axioms RankFiveQ1MinCentral.dim_zero
#print axioms RankFiveQ1MinCentral.square_seed_zero
#print axioms RankFiveQ1MinCentral.min_degree_words
#print axioms RankFiveQ1MinD0.dim_d0
#print axioms RankFiveQ1MinD0.square_seed_zero
#print axioms RankFiveQ1MinD0.min_degree_words
#print axioms RankFiveQ1MinRepeated.normalized_repeated_three
#print axioms RankFiveQ1MinRepeatedDegree.original_repeated_words
#print axioms RankFiveQ1MinRepeatedDegree.original_repeated_degree_three
#print axioms RankFiveQ1MinRepeatedAmbient.ambient_repeated_degree_three
#print axioms RankFiveQ1SharpFourLineLower.no_cubic_any_basis
#print axioms generated
#print axioms rank
#print axioms cubic
#print axioms repeated_positive
#print axioms central_positive
#print axioms scaled_d0_positive
end IndependentQ1MinRepeatedAudit
