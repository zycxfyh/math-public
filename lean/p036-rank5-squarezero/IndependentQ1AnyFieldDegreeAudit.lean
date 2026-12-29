import RankFiveQ1AnyFieldDegree
import IndependentFieldExtensionAudit
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IndependentQ1AnyFieldDegreeAudit
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel
open RankFiveExtension RankFiveQ1AnyFieldDegree RankFiveQ1FieldDegree
open RankFiveQ1Degree RankFivePlenaryDegree MvPolynomial
open scoped BigOperators

abbrev F := ZMod 5
def d : RankFiveBlockModel.Data F F where
  a:=1
  ε:=0
  d0:=0
  v:=1
  w0:=0
  A:=0
  B:=0
def m : Mul F (Space F F):=formulaMul d

/-- Boundary finite field, genuine monogenic algebra with nonzero W.
Here e²=e+n and en=w and all products among N=span(n,w) vanish. -/
theorem finite_generated : Generated m := by
  intro S he hs
  have hn:m e e-e=n:=by ext <;> norm_num [m,formulaMul,formula,d,e,n]
  have hm:m e n=wIn (1:F):=by ext <;> norm_num [m,formulaMul,formula,d,e,n,wIn]
  have hN:n∈S:=hn ▸ S.sub_mem (hs _ he _ he) he
  have hW:wIn (1:F)∈S:=hm ▸ hs _ he _ hN
  apply top_unique
  intro x _
  have hx:x.2.2 • (wIn (K:=F) (1:F))=wIn (K:=F) x.2.2:=by ext <;> simp [wIn,smul_eq_mul]
  rw [RankFiveAmbientCoordinates.decomposition x,←hx]
  exact S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hN)) (S.smul_mem _ hW)

theorem finite_rank : RankAtMostFive m weight := by
  refine ⟨3,by decide,fun i=>if i=2 then -1 else 0,?_⟩
  intro x
  simp only [Finset.sum_range_succ]
  ext <;> simp [m,formulaMul,formula,d,weight,pp_succ,smul_eq_mul] <;> ring

theorem finite_six_words :
    ∀l:List Bool,6≤l.count true→RankFiveQ1DoubleWord.word d.A d.B l=0 :=
  original_six_words_any_field m d (formulaMul_table d) finite_generated finite_rank (by decide) (by decide)

theorem finite_actual_degree :
    ∃b:Module.Basis (Fin (Module.finrank F F)) F F,
      (∀k,(xpoly (K:=F) (n:=Module.finrank F F) d.a d.ε k).totalDegree≤7 ∧
        ∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤7)∧
      ∀u:F,∀w:F,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       ∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i :=
  degree_seven_any_field m d (formulaMul_table d) finite_generated finite_rank (by decide) (by decide)

#check @ambient_degree_seven_any_field
#check @original_six_words_any_field
#check @lifted_rank_table
#check @RankFiveQ1AmbientDegree.ambient_degree_seven
#print axioms ambient_degree_seven_any_field
#print axioms original_six_words_any_field
#print axioms lifted_rank_table
#print axioms RankFiveQ1AmbientDegree.ambient_degree_seven
#print axioms finite_generated
#print axioms finite_rank
#print axioms finite_six_words
#print axioms finite_actual_degree
#print axioms IndependentFieldExtensionAudit.boundary_five
#print axioms IndependentFieldExtensionAudit.degreeSix_vanishes
#print axioms IndependentFieldExtensionAudit.degreeSix_nonzero
end IndependentQ1AnyFieldDegreeAudit
