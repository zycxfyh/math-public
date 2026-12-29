import RankFiveQ1DistinctWordTheorem
import RankFiveQ1OriginalDegree

noncomputable section
namespace RankFiveQ1DistinctDegree
open RankFiveQ1Degree RankFiveQ1OriginalDegree RankFiveQ1DistinctWordTheorem
open RankFiveQ1DoubleWord RankFiveBlockModel RankFiveAmbientRank RankFiveRelationBridge
open RankFiveAmbientCoordinates RankFivePlenaryDegree MvPolynomial
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
variable {n:ℕ}

/-- Reuse the already qualified terms and actual evaluation. A term
has initial degree at most one unless its seed is the quadratic source. -/
def budget (w0:W)(t:Term K W n):Prop:=
    t.poly.totalDegree≤1+t.letters.count true ∨ t.seed=w0

theorem promoteB_budget (w0:W)(t:Term K W n)(ht:budget w0 t):budget w0 (promoteB t):=by
  rcases ht with h|h
  · left; simpa [promoteB] using deg_const_mul_le (2:K) h
  · exact Or.inr h

theorem promoteA_budget (w0:W)(x:P K 1 n)(hx:x.totalDegree≤1)
    (t:Term K W n)(ht:budget w0 t):budget w0 (promoteA x t):=by
  rcases ht with h|h
  · left
    have hh:=deg_const_two_mul_le (2:K) hx h
    simpa [promoteA,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  · exact Or.inr h

theorem expand_budget (w0:W)(x:P K 1 n)(hx:x.totalDegree≤1)
    (ts:List (Term K W n))(ht:∀t∈ts,budget w0 t):
    ∀t∈expand x ts,budget w0 t:=by
  induction ts with
  | nil => simp [expand]
  | cons a ts ih =>
    have ha:=ht a (by simp)
    have hts:∀t∈ts,budget w0 t:=fun t hm=>ht t (by simp [hm])
    intro t hm
    by_cases hc:a.letters.count true<5
    · simp [expand,hc] at hm
      rcases hm with rfl|rfl|hm
      · exact promoteB_budget _ _ ha
      · exact promoteA_budget _ _ hx _ ha
      · exact ih hts _ hm
    · simp [expand,hc] at hm
      rcases hm with rfl|hm
      · exact promoteB_budget _ _ ha
      · exact ih hts _ hm

theorem terms_budget (b:Module.Basis (Fin n) K W)(a ε:K)(d0 v w0:W)(k:ℕ):
    ∀t∈terms b a ε d0 v w0 k,budget w0 t:=by
  induction k with
  | zero =>
    intro t ht
    simp [terms,initialTerms,List.mem_ofFn] at ht
    obtain ⟨i,rfl⟩:=ht
    left; simp
  | succ k ih =>
    intro t ht
    rw [terms,List.mem_append] at ht
    rcases ht with h|h
    · simp [sourceTerms] at h
      rcases h with rfl|rfl|rfl
      · left; simp
      · left
        simpa using deg_const_mul_le (2:K) (xpoly_bound (n:=n) a ε k)
      · exact Or.inr rfl
    · exact expand_budget _ _ (xpoly_bound a ε _) _ ih _ h

theorem coord_bound_four (A B:Module.End K W)(b:Module.Basis (Fin n) K W)(w0:W)
    (kill:∀l:List Bool,4≤l.count true→word A B l=0)
    (killSeed:∀l:List Bool,3≤l.count true→word A B l w0=0)
    (ts:List (Term K W n))(h:∀t∈ts,good t)(hb:∀t∈ts,budget w0 t)(i:Fin n):
    (coord A B b ts i).totalDegree≤4:=by
  induction ts with
  | nil => simp [coord]
  | cons t ts ih =>
    have ht:=h t (by simp)
    have hbt:=hb t (by simp)
    have hs:=ih (fun a ha=>h a (by simp [ha])) (fun a ha=>hb a (by simp [ha]))
    change (C (b.repr (word A B t.letters t.seed) i)*t.poly+coord A B b ts i).totalDegree≤4
    by_cases hc:4≤t.letters.count true
    · rw [kill _ hc,LinearMap.zero_apply,map_zero,Finsupp.zero_apply,C_0,zero_mul,zero_add]
      exact hs
    · rcases hbt with hl|he
      · exact deg_add_le (deg_const_mul_le _ (hl.trans (by omega))) hs
      · by_cases h3:3≤t.letters.count true
        · rw [he,killSeed _ h3,map_zero,Finsupp.zero_apply,C_0,zero_mul,zero_add]
          exact hs
        · exact deg_add_le (deg_const_mul_le _ (ht.2.trans (by omega))) hs

/-- Original rank-five monogenic stable square-zero q1 table with
distinct roots of the chosen quadratic tail; degree at most FOUR for
all iterates, in one fixed basis, and exact actual plenary evaluation. -/
theorem original_distinct_degree_four [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)
    (q2 q1 q0 r s:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)(hrs:r≠s):
    ∃b:Module.Basis (Fin (Module.finrank K W)) K W,
      (∀k,(xpoly (K:=K) (n:=Module.finrank K W) d.a d.ε k).totalDegree≤4 ∧
        (∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤4))∧
      ∀u:K,∀w:W,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       (∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i) := by
  obtain ⟨h4,h3⟩:=original_distinct_words m d ht hg hr hTwo q2 q1 q0 r s hc hp hq hrs
  have kill(l:List Bool)(hl:6≤l.count true)(z:W):word d.A d.B l z=0:=by rw [h4 l (by omega),LinearMap.zero_apply]
  let b:=Module.finBasis K W
  refine ⟨b,fun k=>⟨(xpoly_bound d.a d.ε k).trans (by decide),?_⟩,?_⟩
  · intro i
    exact coord_bound_four d.A d.B b d.w0 h4 h3 _ (terms_good b d.a d.ε d.d0 d.v d.w0 k)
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

#print axioms terms_budget
#print axioms coord_bound_four
#print axioms original_distinct_degree_four
end RankFiveQ1DistinctDegree
