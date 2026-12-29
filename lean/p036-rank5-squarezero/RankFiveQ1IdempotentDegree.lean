import RankFiveQ1IdempotentWords
import RankFiveQ1SemisimpleDegree
import RankFiveQ1AnyFieldDegree

noncomputable section
namespace RankFiveQ1IdempotentDegree
open RankFiveAmbientCoordinates RankFiveAmbientRank RankFiveBlockModel RankFiveSplitTransport
open RankFiveOriginal RankFiveQ1OriginalDegree RankFiveQ1AmbientDegree
open RankFiveQ1Degree RankFiveQ1DoubleWord RankFivePlenaryDegree MvPolynomial
open RankFiveQ1IdempotentWords RankFiveQ1IdempotentImage RankFiveQ1SemisimpleDegree RankFiveQ1DistinctDegree
open scoped BigOperators
variable {K W V:Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

/-- A single original-ground-field basis; all literal plenary
iterates have coordinate polynomials of degree at most three under the actual weight-one idempotent hypothesis.
No algebraic closure or infinite-field hypothesis remains. -/
theorem degree_three_idempotent_any_field [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)
    (ht:Table m d) (hg:Generated m) (hr:RankAtMostFive m weight)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0)(hi:HasIdempotent m) :
    ∃b:Module.Basis (Fin (Module.finrank K W)) K W,
      (∀k,(xpoly (K:=K) (n:=Module.finrank K W) d.a d.ε k).totalDegree≤3 ∧
        (∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤3))∧
      ∀u:K,∀w:W,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       (∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i) := by
  obtain ⟨h4,h3⟩:=original_three_words_idempotent_any_field m d ht hg hr hTwo hThree hi
  have kill(l:List Bool)(hl:6≤l.count true)(z:W):word d.A d.B l z=0:=by rw [h4 l (by omega),LinearMap.zero_apply]
  let b:=Module.finBasis K W
  refine ⟨b,fun k=>⟨(xpoly_bound d.a d.ε k).trans (by decide),?_⟩,?_⟩
  · intro i
    exact coord_bound_three d.A d.B b d.w0 h4 h3 _ (terms_good b d.a d.ε d.d0 d.v d.w0 k)
      (terms_budget b d.a d.ε d.d0 d.v d.w0 k) i
  · intro u w k
    have hh:=eval_iterate d.A d.B b d.a d.ε d.d0 d.v d.w0 kill u w k
    have ha':=actual_iterate m d ht (u,w) k
    rw [ha']
    constructor
    · exact congrArg Prod.fst hh
    · intro i
      rw [coord_eval]
      exact congrArg (fun s:K×W=>b.repr s.2 i) hh

/-- Original arbitrary ambient nonassociative algebra V, not an
assumed coordinate table. After picking the actual quotient lift N
and one fixed basis of S, the literal repeated-square map of every
weight-one element has bounded polynomial coordinates. -/
theorem ambient_degree_three_idempotent_any_field [FiniteDimensional K V]
    (m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:RankFiveOriginal.Conditions m ω E N S)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hi:∃p:V,ω p=1 ∧ m p p=p):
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
  obtain ⟨r,hr,htrain⟩:=h.rank
  have hr':RankAtMostFive T weight:=⟨r,hr,transport_train m ω L hw r htrain⟩
  have hi':HasIdempotent T:=by
    obtain ⟨p,hwp,hpp⟩:=hi
    let x:=L.symm p
    have hLx:L x=p:=L.apply_symm_apply p
    have hx:x.1=1:=by
      change weight x=1
      rw [←hw x,hLx,hwp]
    refine ⟨x.2.1,x.2.2,?_⟩
    have heq:x=(1,x.2.1,x.2.2):=by ext <;> simp [hx]
    rw [←heq]
    apply L.injective
    rw [transport_apply,hLx,hpp]
  obtain ⟨b,hdeg,heval⟩ := degree_three_idempotent_any_field T d ht hg hr' hTwo hThree hi'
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


#print axioms degree_three_idempotent_any_field
#print axioms ambient_degree_three_idempotent_any_field
end RankFiveQ1IdempotentDegree
