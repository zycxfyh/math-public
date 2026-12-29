import RankFivePlenaryBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace RankFivePlenaryBound
open RankFiveGeneralBlock RankFiveAmbientRank RankFivePlenaryBridge
open RankFiveDimThreeFlag
open MvPolynomial
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

/-- Q9.3 restricted to the proven metabelian structural class:
the maximum plenary degree is at most four. Actual native polynomial
coordinates evaluate to the repeated squaring operation, not merely
an abstract recurrence. -/
theorem rank_five_dim_three_plenary_bound
    [IsAlgClosed K] [FiniteDimensional K U] [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (d:RankFiveGeneralBlock.Data K U W)
    (h:∀x y,m x y=RankFiveGeneralBlock.formula d x y)
    (hg:RankFiveCyclicPencil.Generated m) (hr:RankAtMostFive m weight)
    (hd:Module.finrank K W≤3) (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    ∃n:ℕ,∃bU:Module.Basis (Fin (Module.finrank K U)) K U,
      ∃bW:Module.Basis (Fin n) K W,∃s:RankFivePlenaryDegree.Data K (Module.finrank K U) n,
      Module.finrank K W=n ∧
      (∀k,(∀i,((RankFivePlenaryDegree.iterate s k).1 i).totalDegree≤4) ∧
           (∀j,((RankFivePlenaryDegree.iterate s k).2 j).totalDegree≤4)) ∧
      (∀u w k,RankFivePlenaryDegree.evalState (bU.equivFun u) (bW.equivFun w)
          (RankFivePlenaryDegree.iterate s k)=
          encode bU bW (plenary m (xone u w) k).2) := by
  obtain ⟨n,bU,bW,s,hn,hbound,heval⟩:=
    flag_plenary_degree m d h (ambient_W_flag m d h hg hr hd hTwo hThree)
  refine ⟨n,bU,bW,s,hn,?_,heval⟩
  intro k
  obtain ⟨hu,hw⟩:=hbound k
  have hcap:n+1≤4:=by omega
  exact ⟨fun i=>(hu i).trans hcap,fun j=>(hw j).trans hcap⟩

namespace Controls
open RankFivePlenaryDegree
/-- Sharp degree-four recurrence on one affine quotient coordinate
and three stable-square-zero coordinates, in ascending flag order.
This is a recurrence control, not a claim of monogenicity. -/
def chain : RankFivePlenaryDegree.Data ℚ 1 3 where
  ua _:=0
  uE _ _:=1
  wd _:=0
  wC _ _:=0
  wμ i _ _:=if i.val=2 then 1 else 0
  wB _ _:=0
  wA i _ j:=if i.val+1=j.val then 1 else 0
  Bguard _ _ _:=rfl
  Aguard i u j h:=by
    have hn:i.val+1≠j.val:=by omega
    simp [hn]

theorem chain_degree_four :
    ((iterate chain 3).2 0).totalDegree=4 := by
  have he:(iterate chain 3).2 0=(X (Sum.inl (0:Fin 1)) : P ℚ 1 3)^4 := by
    simp [iterate,RankFivePlenaryDegree.step,initial,chain,Fin.sum_univ_succ] <;> ring
  rw [he,totalDegree_X_pow]
#print axioms chain_degree_four
end Controls

#print axioms rank_five_dim_three_plenary_bound
end RankFivePlenaryBound
