import RankFiveQ1OriginalDegree
import RankFiveExtension
import RankFiveFieldStructural
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
namespace RankFiveQ1FieldDegree
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel
open RankFiveExtension RankFiveMatrixBaseChange RankFiveSplitTransport
open RankFiveFieldEmbedding RankFiveFieldStructural RankFiveQ1NormalizeWords
open RankFiveQ1DoubleWord
variable {K L W ι:Type*} [Field K] [Field L] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι]

abbrev Index (ι:Type*) := Fin 1 ⊕ (Fin 1 ⊕ ι)
def fullBasis (b:Module.Basis ι K W):Module.Basis (Index ι) K (Space K W):=
  (Module.Basis.singleton (Fin 1) K).prod ((Module.Basis.singleton (Fin 1) K).prod b)

theorem full_embed (φ:K→+*L)(b:Module.Basis ι K W)(x:Space K W):
    (fullBasis (Pi.basisFun L ι)).equivFun (extendCoord φ b x)=embed φ (fullBasis b) x := by
  funext i
  rcases i with i|i
  · simp [fullBasis,extendCoord,embed,liftVec,Module.Basis.equivFun_apply,
      Module.Basis.prod_repr_inl,Module.Basis.singleton_repr]
  · rcases i with i|i
    · simp [fullBasis,extendCoord,embed,liftVec,Module.Basis.equivFun_apply,
        Module.Basis.prod_repr_inr,Module.Basis.prod_repr_inl,Module.Basis.singleton_repr]
    · simp [fullBasis,extendCoord,embed,liftVec,Module.Basis.equivFun_apply,
        Module.Basis.prod_repr_inr,Pi.basisFun_repr]

/-- Actual scalar extension of the table agrees with the previously
verified homogeneous finite/infinite field rank extension. We use the
native product basis and bilinear extensionality, not a field-oracle. -/
theorem lifted_rank_table (φ:K→+*L)(b:Module.Basis ι K W)
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0):
    RankAtMostFive (formulaMul (liftData φ b d)) weight:=by
  let C:=fullBasis b
  let B:=fullBasis (Pi.basisFun L ι)
  let E:=B.equivFun
  let M:=extendedMul φ C m
  let η:=extendedWeight φ C (weight:Space K W→ₗ[K]K)
  have hE(x:Space K W): E (extendCoord φ b x)=embed φ C x:=full_embed φ b x
  have hb(i:Index ι):extendCoord φ b (C i)=B i:=by
    apply E.injective
    rw [hE,embed_basis]
    funext j
    by_cases h:i=j
    · subst j; simp [E]
    · have hrev:j≠i:=Ne.symm h
      simp [E,Module.Basis.equivFun_apply,Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply,h,hrev]
  have hmul:formulaMul (liftData φ b d)=transport M E:=by
    apply LinearMap.ext_basis B B
    intro i j
    apply E.injective
    rw [←hb i,←hb j,transport_apply,hE,hE]
    have hp:=extend_formula φ b d (C i) (C j)
    change E (formula (liftData φ b d) (extendCoord φ b (C i)) (extendCoord φ b (C j)))=_
    rw [←hp,←exact_product m d ht,hE]
    exact embed_product φ C m _ _
  have hw:∀x:Space L (ι→L),η (E x)=weight x:=by
    have heq:η.comp E.toLinearMap=weight:=by
      apply B.ext
      intro i
      change η (E (B i))=weight (B i)
      rw [←hb i,hE,embed_weight]
      rfl
    intro x
    exact congrArg (fun f:Space L (ι→L)→ₗ[L]L=>f x) heq
  obtain ⟨r,hr',ht'⟩:=extended_rank φ C m weight hTwo hThree hr
  rw [hmul]
  exact ⟨r,hr',transport_train M η E hw r ht'⟩

theorem lifted_generated_table (φ:K→+*L)(b:Module.Basis ι K W)
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m):
    Generated (formulaMul (liftData φ b d)):=by
  have hm(x y:Space K W):extendCoord φ b (m x y)=
      formulaMul (liftData φ b d) (extendCoord φ b x) (extendCoord φ b y):=by
    rw [exact_product m d ht]
    exact extend_formula φ b d x y
  have hh:=extension_generated m (formulaMul (liftData φ b d)) φ (extendCoord φ b) e
    (extend_spans φ b) hg hm
  simpa [extend_e,RankFiveDimThreeAmbient.Generated,RankFiveAmbientCoordinates.Generated] using hh

theorem lifted_word (φ:K→+*L)(b:Module.Basis ι K W)(A B:Module.End K W)(l:List Bool):
    liftEnd φ b (word A B l)=word (liftEnd φ b A) (liftEnd φ b B) l:=by
  induction l with
  | nil => simp [word]
  | cons x t ih => cases x <;> simp [word,letter,map_mul,ih]

/-- The original six-A annihilation holds over every field of
characteristic different from two and three, including finite fields.
The actual rank identity is lifted by homogeneous coefficient
uniqueness, and the resulting native word equality descends injectively. -/
theorem original_six_words_any_field [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0):
    ∀l:List Bool,6≤l.count true→word d.A d.B l=0:=by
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
      φ (2:K) = (2:L) := by exact map_ofNat φ 2
      _=0:=he
      _=φ 0:=(map_zero φ).symm
  have h3:(3:L)≠0:=by
    intro he; apply hThree; apply φ.injective
    calc
      φ (3:K) = (3:L) := by exact map_ofNat φ 3
      _=0:=he
      _=φ 0:=(map_zero φ).symm
  have hkill:=original_six_words M D (formulaMul_table D) hg' hr' h2 h3
  intro l hl
  have h':liftEnd φ b (word d.A d.B l)=0:=by rw [lifted_word]; exact hkill l hl
  ext x
  apply liftVec_injective φ b
  rw [←liftEnd_vec,h']
  simp [liftVec_zero]

#print axioms lifted_rank_table
#print axioms lifted_generated_table
#print axioms original_six_words_any_field
end RankFiveQ1FieldDegree
