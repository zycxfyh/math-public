import RankFiveQ1MinRepeatedDegree
import RankFiveQ1SemisimpleAmbient

noncomputable section
namespace RankFiveQ1MinRepeatedAmbient
open RankFiveAmbientCoordinates RankFiveAmbientRank RankFiveBlockModel RankFiveSplitTransport
open RankFiveOriginal RankFiveQ1OriginalDegree RankFiveQ1AmbientDegree RankFiveRelationBridge
open RankFiveQ1Degree RankFiveQ1DoubleWord RankFivePlenaryDegree MvPolynomial
open RankFiveQ1SemisimpleDegree RankFiveQ1DistinctDegree RankFiveAffineRelation
open scoped BigOperators
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]

open RankFiveQ1MinRepeatedDegree RankFiveQ1SemisimpleAmbient

theorem ambient_repeated_degree_three [IsAlgClosed K] [FiniteDimensional K V]
    (m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:RankFiveOriginal.Conditions m ω E N S)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hdim:Module.finrank K S≤5)
    (q2 q1 q0 r:K)(hc:CubicRelation (actualData m ω E N S h) q2 q1 q0)
    (hp:q2+(actualData m ω E N S h).ε=-(2*r))
    (hq:q1+(actualData m ω E N S h).ε*(q2+(actualData m ω E N S h).ε)=r*r):
    ∃b:Module.Basis (Fin (Module.finrank K S)) K S,
    ∃f:ℕ→P K 1 (Module.finrank K S),
    ∃g:ℕ→Fin (Module.finrank K S)→P K 1 (Module.finrank K S),
      (∀k,(f k).totalDegree≤3 ∧ ∀i,(g k i).totalDegree≤3) ∧
      ∀u:K,∀w:S,∀k,
        let η:Fin 1 ⊕ Fin (Module.finrank K S)→K:=Sum.elim (fun _=>u) (b.equivFun w)
        ambientPlenary m (E+u • N+w.1) k =
          E+eval η (f k) • N+
            ∑i,eval η (g k i) • (b i).1 := by
  let L:=splitEquiv ω E N S h.split
  let T:=transport m L
  let d:=tableData T
  have he:L e=E:=splitEquiv_e ω E N S h.split
  have hw(x:Space K S):ω (L x)=weight x:=split_weight ω E N S h.split x
  have ht:Table T d:=transported_table m ω E N S h
  have hg:Generated T:=transport_generated m E L he h.gen
  obtain ⟨rankN,hr,htrain⟩:=h.rank
  have hr':RankAtMostFive T weight:=⟨rankN,hr,transport_train m ω L hw rankN htrain⟩
  obtain ⟨b,hdeg,heval⟩ := original_repeated_degree_three T d ht hg hr' hTwo hThree hdim q2 q1 q0 r hc hp hq
  refine ⟨b,xpoly d.a d.ε,fun k=>coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k),hdeg,?_⟩
  intro u w k
  let z:=RankFivePlenaryBridge.plenary T (xone u w) k
  have h1:z.1=1:=by
    change (RankFivePlenaryBridge.plenary T (xone u w) k).1=1
    rw [actual_iterate T d ht (u,w) k]
    rfl
  obtain ⟨hu,hW⟩:=heval u w k
  let η:Fin 1 ⊕ Fin (Module.finrank K S)→K:=Sum.elim (fun _=>u) (b.equivFun w)
  change eval η (xpoly d.a d.ε k)=z.2.1 at hu
  change ∀i,eval η (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr z.2.2 i at hW
  change ambientPlenary m (E+u • N+w.1) k=_
  have hl:L (xone u w)=E+u • N+w.1:=by simp [L,splitEquiv_apply,splitMap,xone]
  rw [←hl,←transport_plenary m L (xone u w) k]
  change L z=_
  have hsum : (∑i,eval η (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i) • (b i).1)=z.2.2.1:=by
    simp only [hW]
    simpa only [map_sum,map_smul,Submodule.subtype_apply] using congrArg S.subtype (b.sum_repr z.2.2)
  rw [hu,hsum]
  change z.1 • E+z.2.1 • N+z.2.2.1=_
  rw [h1,one_smul]



#print axioms ambient_repeated_degree_three
end RankFiveQ1MinRepeatedAmbient
