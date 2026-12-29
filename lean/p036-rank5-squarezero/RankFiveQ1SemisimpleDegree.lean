import RankFiveQ1SemisimpleWords

noncomputable section
namespace RankFiveQ1SemisimpleDegree
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord RankFiveQ1NormalizeWords
open RankFiveQ1SemisimpleWords RankFiveQ1Degree RankFiveQ1OriginalDegree RankFiveQ1DistinctDegree
open RankFivePlenaryDegree MvPolynomial
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem original_words [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)
    (q2 q1 q0 r s:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)(hrs:r≠s)
    (hP:∀x,quad d.B (-(r+s)) (r*s) x=0):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  have han:=scalar_a_nonzero m d ht hg
  have hA:=train_four_zero m d ht hTwo (rank_pad m weight hr)
  let nd:=RankFiveSharpThreeNormalize.normalize d
  have hAn:FourZero nd.A:=by
    intro x
    simp [nd,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hA x]
  obtain ⟨h3,h2⟩:=normalized nd r s q2 q1 q0 hrs hTwo rfl rfl hAn
    (RankFiveSharpThreeNormalize.normalize_relation d han q2 q1 q0 hc) hp hq hP
  have h3':∀l:List Bool,3≤l.count true→word d.A d.B l=0:=by
    intro l hl
    have hh:=h3 l hl
    change word (d.a • d.A) d.B l=0 at hh
    rw [scale_word] at hh
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  refine ⟨h3',?_⟩
  intro l hl
  have hh:=h2 l hl
  change word (d.a • d.A) d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0 at hh
  rw [scale_word,LinearMap.smul_apply] at hh
  have hh':word d.A d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0:=(smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  have hcnt:3≤(l++[true]).count true:=by simp [List.count_append]; omega
  have hhA:word d.A d.B l (d.A d.d0)=0:=by
    have he:=congrArg (fun f:E=>f d.d0) (h3' (l++[true]) hcnt)
    rw [word_append] at he
    simpa [word,letter,Module.End.mul_apply] using he
  rw [map_add,map_smul,map_smul,hhA,smul_zero,add_zero] at hh'
  exact (smul_eq_zero.mp hh').resolve_left (pow_ne_zero _ han)

theorem coord_bound_three {n:ℕ}(A B:E)(b:Module.Basis (Fin n) K W)(w0:W)
    (kill:∀l:List Bool,3≤l.count true→word A B l=0)
    (killSeed:∀l:List Bool,2≤l.count true→word A B l w0=0)
    (ts:List (Term K W n))(h:∀t∈ts,good t)(hb:∀t∈ts,budget w0 t)(i:Fin n):
    (coord A B b ts i).totalDegree≤3:=by
  induction ts with
  | nil => simp [coord]
  | cons t ts ih =>
    have ht:=h t (by simp)
    have hbt:=hb t (by simp)
    have hs:=ih (fun a ha=>h a (by simp [ha])) (fun a ha=>hb a (by simp [ha]))
    change (C (b.repr (word A B t.letters t.seed) i)*t.poly+coord A B b ts i).totalDegree≤3
    by_cases hc:3≤t.letters.count true
    · rw [kill _ hc,LinearMap.zero_apply,map_zero,Finsupp.zero_apply,C_0,zero_mul,zero_add]
      exact hs
    · rcases hbt with hl|he
      · exact deg_add_le (deg_const_mul_le _ (hl.trans (by omega))) hs
      · by_cases h3:2≤t.letters.count true
        · rw [he,killSeed _ h3,map_zero,Finsupp.zero_apply,C_0,zero_mul,zero_add]
          exact hs
        · exact deg_add_le (deg_const_mul_le _ (ht.2.trans (by omega))) hs

/-- Entire dimension-independent semisimple distinct-root branch is
cubic, not quartic. No assumption of A commuting with B. The
quadratic tail of the chosen original train cubic annihilates B. -/
theorem original_semisimple_degree_three [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)
    (q2 q1 q0 r s:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)(hrs:r≠s)
    (hP:∀x,quad d.B (-(r+s)) (r*s) x=0):
    ∃b:Module.Basis (Fin (Module.finrank K W)) K W,
      (∀k,(xpoly (K:=K) (n:=Module.finrank K W) d.a d.ε k).totalDegree≤3 ∧
        (∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤3))∧
      ∀u:K,∀w:W,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       (∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i) := by
  obtain ⟨h3,h2⟩:=original_words m d ht hg hr hTwo q2 q1 q0 r s hc hp hq hrs hP
  have kill(l:List Bool)(hl:6≤l.count true)(z:W):word d.A d.B l z=0:=by rw [h3 l (by omega),LinearMap.zero_apply]
  let b:=Module.finBasis K W
  refine ⟨b,fun k=>⟨(xpoly_bound d.a d.ε k).trans (by decide),?_⟩,?_⟩
  · intro i
    exact coord_bound_three d.A d.B b d.w0 h3 h2 _ (terms_good b d.a d.ε d.d0 d.v d.w0 k)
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

#print axioms original_words
#print axioms coord_bound_three
#print axioms original_semisimple_degree_three
end RankFiveQ1SemisimpleDegree
