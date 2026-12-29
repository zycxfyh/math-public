import RankFiveQ1MinRepeated
import RankFiveQ1SemisimpleDegree
noncomputable section
namespace RankFiveQ1MinRepeatedDegree
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1NormalizeWords RankFiveQ1DoubleWord
open RankFiveQ1QuotientSquare RankFiveQ1MinRepeated RankFiveQ1SemisimpleDegree
open RankFiveQ1FieldDegree RankFiveExtension RankFiveMatrixBaseChange RankFiveFieldEmbedding
open RankFiveQ1Degree RankFiveQ1OriginalDegree RankFivePlenaryDegree MvPolynomial RankFiveQ1DistinctDegree
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem original_repeated_words [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hdim:Module.finrank K W≤5)(q2 q1 q0 r:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(2*r))(hq:q1+d.ε*(q2+d.ε)=r*r):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  have han:=scalar_a_nonzero m d ht hg
  have hA:=train_four_zero m d ht hTwo (rank_pad m weight hr)
  let nd:=RankFiveSharpThreeNormalize.normalize d
  let nm:=pull m (frame d han)
  have hAn:FourZero nd.A:=by
    intro x; simp [nd,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hA x]
  obtain ⟨h4,h3⟩:=normalized_repeated_three nm nd (pull_table m d ht han) (pull_generated m d hg han)
    hdim rfl rfl hTwo hThree hAn q2 q1 q0 r (RankFiveSharpThreeNormalize.normalize_relation d han q2 q1 q0 hc) hp hq
  have h4':∀l:List Bool,3≤l.count true→word d.A d.B l=0:=by
    intro l hl
    have hh:=h4 l hl
    change word (d.a • d.A) d.B l=0 at hh
    rw [scale_word] at hh
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  refine ⟨h4',?_⟩
  intro l hl
  have hh:=h3 l hl
  change word (d.a • d.A) d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0 at hh
  rw [scale_word,LinearMap.smul_apply] at hh
  have hh':word d.A d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0:=(smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  have hcnt:3≤(l++[true]).count true:=by simp [List.count_append]; omega
  have hhA:word d.A d.B l (d.A d.d0)=0:=by
    have he:=congrArg (fun f:E=>f d.d0) (h4' (l++[true]) hcnt)
    rw [word_append] at he
    simpa [word,letter,Module.End.mul_apply] using he
  rw [map_add,map_smul,map_smul,hhA,smul_zero,add_zero] at hh'
  exact (smul_eq_zero.mp hh').resolve_left (pow_ne_zero _ han)

theorem original_repeated_degree_three [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)
    (hThree:(3:K)≠0)(hdim:Module.finrank K W≤5)
    (q2 q1 q0 r:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(2*r))(hq:q1+d.ε*(q2+d.ε)=r*r):
    ∃b:Module.Basis (Fin (Module.finrank K W)) K W,
      (∀k,(xpoly (K:=K) (n:=Module.finrank K W) d.a d.ε k).totalDegree≤3 ∧
        (∀i,(coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i).totalDegree≤3))∧
      ∀u:K,∀w:W,∀k,
       let x:=RankFivePlenaryBridge.plenary m (xone u w) k
       eval (Sum.elim (fun _=>u) (b.equivFun w)) (xpoly d.a d.ε k)=x.2.1∧
       (∀i,eval (Sum.elim (fun _=>u) (b.equivFun w))
          (coord d.A d.B b (terms b d.a d.ε d.d0 d.v d.w0 k) i)=b.repr x.2.2 i) := by
  obtain ⟨h3,h2⟩:=original_repeated_words m d ht hg hr hTwo hThree hdim q2 q1 q0 r hc hp hq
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


#print axioms original_repeated_words
#print axioms original_repeated_degree_three
end RankFiveQ1MinRepeatedDegree
