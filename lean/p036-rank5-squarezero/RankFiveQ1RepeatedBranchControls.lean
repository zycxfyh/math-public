import RankFiveQ1SharpFourDegree

noncomputable section
namespace RankFiveQ1RepeatedBranchControls
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveExtension RankFiveQ1DoubleWord RankFiveQ1RepeatedFour
open RankFiveInvariantTransfer

/-- True rational 3-dimensional monogenic algebras, one for every
root case. The larger W6 exact witness independently exercises a
nontrivial noncommuting operator pair. -/
def d (ε b:ℚ):Data ℚ ℚ where
  a:=1
  ε:=ε
  d0:=0
  v:=1
  w0:=0
  A:=0
  B:=b • 1
def m (ε b:ℚ):Mul ℚ (Space ℚ ℚ):=formulaMul (d ε b)

theorem generated(ε b:ℚ):Generated (m ε b) := by
  intro S he hs
  have hn:m ε b e e-e=n:=by ext <;> norm_num [m,formulaMul,formula,d,e,n]
  have hm:m ε b e n-ε • n=wIn (1:ℚ):=by ext <;> norm_num [m,formulaMul,formula,d,e,n,wIn,smul_eq_mul]
  have hN:n∈S:=hn ▸ S.sub_mem (hs _ he _ he) he
  have hW:wIn (1:ℚ)∈S:=hm ▸ S.sub_mem (hs _ he _ hN) (S.smul_mem _ hN)
  apply top_unique
  intro x _
  have hx:x.2.2 • (wIn (K:=ℚ) (1:ℚ))=wIn (K:=ℚ) x.2.2:=by ext <;> simp [wIn,smul_eq_mul]
  rw [RankFiveAmbientCoordinates.decomposition x,←hx]
  exact S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hN)) (S.smul_mem _ hW)

def q2(ε b:ℚ):ℚ:=-(ε+2*b)
def q1(ε b:ℚ):ℚ:=b*b+2*ε*b
def q0(ε b:ℚ):ℚ:= -ε*b*b

theorem cubic (ε b:ℚ):CubicRelation (d ε b) (q2 ε b) (q1 ε b) (q0 ε b):=by
  intro β w
  ext <;> simp [d,stepL,RankFiveBlockModel.step,baseY,defect,defectY,col,D,alpha,q2,q1,q0,
    LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul] <;> ring

theorem rank (ε b:ℚ):RankAtMostFive (m ε b) weight := by
  refine ⟨4,by decide,fun i=>if i=3 then q2 ε b-1 else if i=2 then q1 ε b-q2 ε b else
    if i=1 then q0 ε b-q1 ε b else -q0 ε b,?_⟩
  intro x
  simp only [Finset.sum_range_succ]
  ext <;> simp [m,formulaMul,formula,d,weight,pp_succ,smul_eq_mul,q2,q1,q0,
    LinearMap.smul_apply,Module.End.one_apply] <;> ring

theorem repeated (ε b:ℚ):
    (∀l:List Bool,4≤l.count true→word (d ε b).A (d ε b).B l=0) ∧
    (∀l:List Bool,3≤l.count true→word (d ε b).A (d ε b).B l (d ε b).w0=0):=
  RankFiveQ1SharpFourWords.original_four_words_any_field (m ε b) (d ε b)
    (formulaMul_table (d ε b)) (generated ε b) (rank ε b) (by norm_num) (by norm_num)

theorem exact_tail (ε b:ℚ) :
    CubicRelation (d ε b) (q2 ε b) (q1 ε b) (q0 ε b) ∧
    q2 ε b+(d ε b).ε=-(2*b) ∧
    q1 ε b+(d ε b).ε*(q2 ε b+(d ε b).ε)=b*b:=by
  exact ⟨cubic ε b,by simp [q2,d] <;> ring,by simp [q1,q2,d] <;> ring⟩

theorem nonzero_cross: (1-0:ℚ)*(2*1-1)≠0 ∧
    (∀l:List Bool,4≤l.count true→word (d 0 1).A (d 0 1).B l=0):=
  ⟨by norm_num,(repeated 0 1).1⟩
theorem central_case: (4*(1/2)-2*(1/2)-1:ℚ)=0 ∧
    (∀l:List Bool,3≤l.count true→word (d (1/2) (1/2)).A (d (1/2) (1/2)).B l (d (1/2) (1/2)).w0=0):=
  ⟨by norm_num,(repeated (1/2) (1/2)).2⟩
theorem scaled_d0: (2*(1/2)-1:ℚ)=0 ∧ (4*(1/2)-2*0-1:ℚ)≠0 ∧
    (∀l:List Bool,3≤l.count true→word (d 0 (1/2)).A (d 0 (1/2)).B l (d 0 (1/2)).w0=0):=
  ⟨by norm_num,by norm_num,(repeated 0 (1/2)).2⟩
theorem scaled_d2: (2*0-1:ℚ)≠0 ∧ (0-0:ℚ)=0 ∧
    (∀l:List Bool,3≤l.count true→word (d 0 0).A (d 0 0).B l (d 0 0).w0=0):=
  ⟨by norm_num,by norm_num,(repeated 0 0).2⟩

#print axioms generated
#print axioms cubic
#print axioms rank
#print axioms repeated
#print axioms exact_tail
#print axioms nonzero_cross
#print axioms central_case
#print axioms scaled_d0
#print axioms scaled_d2
end RankFiveQ1RepeatedBranchControls
