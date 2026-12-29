import RankFiveQ1IdempotentDistinct
import RankFiveQ1IdempotentRepeated
import RankFiveQ1FieldDegree

noncomputable section
namespace RankFiveQ1IdempotentWords
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1NormalizeWords RankFiveQ1DoubleWord
open RankFiveQ1QuotientSquare RankFiveQ1DistinctWordTheorem RankFiveQ1RepeatedFour
open RankFiveQ1IdempotentImage RankFiveQ1IdempotentRepeated RankFiveQ1IdempotentDistinct
open RankFiveQ1FieldDegree RankFiveExtension RankFiveMatrixBaseChange RankFiveFieldEmbedding
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Actual rank at most five and monogenicity choose a cubic relation.
Both possibilities for its quadratic tail now give the same word bound. -/
theorem original_three_words_idempotent [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hi:HasIdempotent m):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  have han:=scalar_a_nonzero m d ht hg
  have hA:=train_four_zero m d ht hTwo (rank_pad m weight hr)
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d ht (rank_pad m weight hr)
  obtain ⟨r,s,hp,hq⟩:=split_quadratic (q2+d.ε) (q1+d.ε*(q2+d.ε))
  let nd:=RankFiveSharpThreeNormalize.normalize d
  let nm:=pull m (frame d han)
  have hnid:HasIdempotent nm:=by
    obtain ⟨u,z,hz⟩:=hi
    let x:Space K W:=(frame d han).symm (1,u,z)
    have hx:x.1=1:=rfl
    refine ⟨x.2.1,x.2.2,?_⟩
    have he:x=(1,x.2.1,x.2.2):=by ext <;> simp [hx]
    rw [←he]
    apply (frame d han).injective
    rw [show (frame d han) (nm x x)=m ((frame d han) x) ((frame d han) x) from pull_exact m (frame d han) x x]
    simpa [x] using hz
  have hAn:FourZero nd.A:=by
    intro x; simp [nd,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hA x]
  have hn:(∀l:List Bool,3≤l.count true→word nd.A nd.B l=0)∧
      (∀l:List Bool,2≤l.count true→word nd.A nd.B l nd.w0=0):=by
    by_cases hrs:r=s
    · subst s
      have hp':q2+d.ε=-(2*r):=by rw [hp];ring
      exact normalized_repeated_three_idempotent nm nd (pull_table m d ht han) (pull_generated m d hg han)
        hnid rfl rfl hTwo hThree hAn q2 q1 q0 r (RankFiveSharpThreeNormalize.normalize_relation d han q2 q1 q0 hc) hp' hq
    · exact normalized_distinct_three_idempotent nm nd (pull_table m d ht han) (pull_generated m d hg han)
        hnid rfl rfl hTwo hAn q2 q1 q0 r s hrs (RankFiveSharpThreeNormalize.normalize_relation d han q2 q1 q0 hc) hp hq
  obtain ⟨h4,h3⟩:=hn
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

/-- Both the operator identity and the quadratic-seed identity descend
along the same already verified injective scalar extension. -/
theorem original_three_words_idempotent_any_field [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hi:HasIdempotent m):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  let L:=AlgebraicClosure K
  let φ:=algebraMap K L
  let b:=Module.finBasis K W
  let D:=liftData φ b d
  let M:=formulaMul D
  have hr':RankAtMostFive M weight:=lifted_rank_table φ b m d ht hr hTwo hThree
  have hg':Generated M:=lifted_generated_table φ b m d ht hg
  have h2:(2:L)≠0:=by
    intro he; apply hTwo; apply φ.injective
    calc
      φ (2:K)=(2:L):=map_ofNat φ 2
      _=0:=he
      _=φ 0:=(map_zero φ).symm
  have h3:(3:L)≠0:=by
    intro he; apply hThree; apply φ.injective
    calc
      φ (3:K)=(3:L):=map_ofNat φ 3
      _=0:=he
      _=φ 0:=(map_zero φ).symm
  have hi':HasIdempotent M:=by
    obtain ⟨u,z,hz⟩:=hi
    refine ⟨φ u,liftVec φ b z,?_⟩
    have hh:=congrArg (extendCoord φ b) hz
    rw [exact_product m d ht,extend_formula] at hh
    simpa [extendCoord,M,RankFiveExtension.formulaMul] using hh
  obtain ⟨hop,hseed⟩:=original_three_words_idempotent M D (formulaMul_table D) hg' hr' h2 h3 hi'
  constructor
  · intro l hl
    have hh:liftEnd φ b (word d.A d.B l)=0:=by rw [lifted_word]; exact hop l hl
    ext x
    apply liftVec_injective φ b
    rw [←liftEnd_vec,hh]
    simp [liftVec_zero]
  · intro l hl
    have hh:=hseed l hl
    change word (liftEnd φ b d.A) (liftEnd φ b d.B) l (liftVec φ b d.w0)=0 at hh
    rw [←lifted_word,liftEnd_vec] at hh
    apply liftVec_injective φ b
    rwa [liftVec_zero]

#print axioms original_three_words_idempotent
#print axioms original_three_words_idempotent_any_field
end RankFiveQ1IdempotentWords
