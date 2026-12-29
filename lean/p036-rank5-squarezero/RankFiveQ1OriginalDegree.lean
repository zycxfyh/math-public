import RankFiveQ1Degree
import RankFiveGonshorFlag

noncomputable section
namespace RankFiveQ1OriginalDegree
open RankFiveQ1Degree RankFiveQ1NormalizeWords RankFiveQ1DoubleWord
open RankFiveAmbientRank RankFiveBlockModel RankFiveAmbientCoordinates RankFiveFullFlag
open RankFivePlenaryDegree MvPolynomial
open scoped BigOperators
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

private theorem sum_ofFn {n:ℕ} (f:Fin n→W) : (List.ofFn f).sum=∑i,f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem initial_value (A B:Module.End K W) {n:ℕ} (b:Module.Basis (Fin n) K W)
    (u:K) (w:W) : valueTerms A B u (b.equivFun w) (initialTerms b)=w := by
  rw [initialTerms,valueTerms,List.map_ofFn,sum_ofFn]
  simpa [valueTerm,word,Module.End.one_apply,Module.Basis.equivFun_apply] using b.sum_repr w

def stepValue (A B:Module.End K W) (a ε:K) (d0 v w0:W) (s:K×W) : K×W :=
  (a+2*ε*s.1,d0+(2*s.1) • v+s.1^2 • w0+(2:K) • B s.2+(2*s.1) • A s.2)

theorem eval_iterate (A B:Module.End K W) {n:ℕ} (b:Module.Basis (Fin n) K W)
    (a ε:K) (d0 v w0:W) (kill:∀l:List Bool,6≤l.count true→∀z:W,word A B l z=0)
    (u:K) (w:W) (k:ℕ) :
    (eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly (K:=K) (n:=n) a ε k),
      valueTerms A B u (b.equivFun w) (terms b a ε d0 v w0 k)) =
      (stepValue A B a ε d0 v w0)^[k] (u,w) := by
  induction k with
  | zero =>
    change (_,valueTerms A B u (b.equivFun w) (initialTerms b))=(u,w)
    rw [initial_value]
    simp [xpoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply',←ih]
    apply Prod.ext
    · simp [xpoly,stepValue]
    · simp only [terms,valueTerms,List.map_append,List.sum_append,stepValue]
      have hExp:=expand_value A B kill (xpoly (K:=K) (n:=n) a ε k) u (b.equivFun w) (terms b a ε d0 v w0 k)
      change valueTerms A B u (b.equivFun w) (sourceTerms d0 v w0 (xpoly a ε k))+
        valueTerms A B u (b.equivFun w) (expand (xpoly a ε k) (terms b a ε d0 v w0 k))=_
      rw [hExp]
      simp [sourceTerms,valueTerms,valueTerm,word,Module.End.one_apply] <;> module

theorem square_value (m:Mul K (Space K W)) (d:Data K W)
    (ht:Table m d) (s:K×W) :
    m (xone s.1 s.2) (xone s.1 s.2)=
      xone (stepValue d.A d.B d.a d.ε d.d0 d.v d.w0 s).1 (stepValue d.A d.B d.a d.ε d.d0 d.v d.w0 s).2 := by
  rw [exact_product m d ht]
  ext <;> simp [formula,xone,stepValue,LinearMap.add_apply,
    LinearMap.smul_apply,Module.End.one_apply,smul_add,smul_smul] <;> first | solve | module | ring

theorem actual_iterate (m:Mul K (Space K W)) (d:Data K W)
    (ht:Table m d)
    (s:K×W) (k:ℕ) :
    RankFivePlenaryBridge.plenary m (xone s.1 s.2) k=
      xone (((stepValue d.A d.B d.a d.ε d.d0 d.v d.w0)^[k]) s).1 (((stepValue d.A d.B d.a d.ε d.d0 d.v d.w0)^[k]) s).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RankFivePlenaryBridge.plenary,ih,square_value m d ht,
      Function.iterate_succ_apply']

/-- Arbitrary finite W dimension, actual original q=1 stable
square-zero Table, genuine monogenicity and principal rank at most 5.
No commutation or specified spectrum. All repeated-square coordinate
polynomials have degree ≤7, in a single fixed ordinary basis. -/
theorem original_degree_seven [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W)) (d:Data K W)
    (ht:Table m d) (hg:Generated m) (hr:RankAtMostFive m weight)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    ∃b:Module.Basis (Fin (Module.finrank K W)) K W,
      (∀k,(xpoly (K:=K) (n:=Module.finrank K W) d.a d.ε k).totalDegree≤7 ∧
        (∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤7))∧
      ∀u:K,∀w:W,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       (∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i) := by
  have hkill:=original_six_words m d ht hg hr hTwo hThree
  have kill(l:List Bool)(hl:6≤l.count true)(z:W):word d.A d.B l z=0:=by rw [hkill l hl,LinearMap.zero_apply]
  let b:=Module.finBasis K W
  refine ⟨b,fun k=>every_iterate_bound d.A d.B b d.a d.ε d.d0 d.v d.w0 k,?_⟩
  intro u w k
  have hh:=eval_iterate d.A d.B b d.a d.ε d.d0 d.v d.w0 kill u w k
  have ha':=actual_iterate m d ht (u,w) k
  rw [ha']
  constructor
  · exact congrArg Prod.fst hh
  · intro i
    rw [coord_eval]
    exact congrArg (fun s:K×W=>b.repr s.2 i) hh

#print axioms square_value
#print axioms actual_iterate
#print axioms original_degree_seven
end RankFiveQ1OriginalDegree
