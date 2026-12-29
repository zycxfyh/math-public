import RankFiveQ1SixWords
import RankFiveSharpThreeNormalize

noncomputable section
namespace RankFiveQ1NormalizeWords
open RankFiveAmbientCoordinates RankFiveAmbientRank RankFiveBlockModel RankFiveRelationBridge
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1SixWords RankFiveQ1DoubleWord
open RankFiveSharpThreeNormalize
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

def frame (d:Data K W)(ha:d.a≠0):Space K W≃ₗ[K]Space K W where
  toFun x:=(x.1,d.a*x.2.1,x.2.1 • d.d0+x.2.2)
  invFun x:=(x.1,d.a⁻¹*x.2.1,x.2.2-(d.a⁻¹*x.2.1) • d.d0)
  left_inv x:=by
    have hh:d.a⁻¹*(d.a*x.2.1)=x.2.1:=by rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul]
    ext <;> simp [hh] <;> abel
  right_inv x:=by
    have hh:d.a*(d.a⁻¹*x.2.1)=x.2.1:=by rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
    ext <;> simp [hh] <;> abel
  map_add' x y:=by ext <;> simp [mul_add,add_smul] <;> abel
  map_smul' c x:=by
    ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]; ring
    · simp [smul_eq_mul,smul_add,smul_smul]

theorem frame_formula (d:Data K W)(ha:d.a≠0)(x y:Space K W):
    frame d ha (formula (RankFiveSharpThreeNormalize.normalize d) x y)=formula d (frame d ha x) (frame d ha y) := by
  ext
  · rfl
  · simp [frame,formula,RankFiveSharpThreeNormalize.normalize] <;> ring
  · simp [frame,formula,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_add,map_smul,map_sub,smul_add,
      smul_sub,smul_smul] <;> module

def pull (m:Mul K (Space K W))(f:Space K W≃ₗ[K]Space K W):
    Mul K (Space K W) where
  toFun x:= f.symm.toLinearMap.comp ((m (f x)).comp f.toLinearMap)
  map_add' x y:=by
    apply LinearMap.ext
    intro z
    change f.symm (m (f (x+y)) (f z))=f.symm (m (f x) (f z))+f.symm (m (f y) (f z))
    simp only [map_add,LinearMap.add_apply]
  map_smul' c x:=by
    apply LinearMap.ext
    intro z
    change f.symm (m (f (c • x)) (f z))=c • f.symm (m (f x) (f z))
    simp only [map_smul,LinearMap.smul_apply]

theorem pull_exact (m:Mul K (Space K W))(f:Space K W≃ₗ[K]Space K W)(x y:Space K W):
    f (pull m f x y)=m (f x) (f y):=by simp [pull]

theorem pull_formula (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(ha:d.a≠0)(x y:Space K W):
    pull m (frame d ha) x y=formula (RankFiveSharpThreeNormalize.normalize d) x y:=by
  apply (frame d ha).injective
  rw [pull_exact,frame_formula,exact_product m d ht]

theorem pull_table (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(ha:d.a≠0):
    Table (pull m (frame d ha)) (RankFiveSharpThreeNormalize.normalize d):=by
  constructor
  · intro x y
    apply (frame d ha).injective
    rw [pull_exact,pull_exact,ht.comm]
  · rw [pull_formula m d ht ha]; ext <;> simp [formula,e,RankFiveSharpThreeNormalize.normalize]
  · rw [pull_formula m d ht ha]; ext <;> simp [formula,e,n,RankFiveSharpThreeNormalize.normalize]
  · intro w; rw [pull_formula m d ht ha]; ext <;> simp [formula,e,wIn,RankFiveSharpThreeNormalize.normalize]
  · rw [pull_formula m d ht ha]; ext <;> simp [formula,n,wIn,RankFiveSharpThreeNormalize.normalize]
  · intro w; rw [pull_formula m d ht ha]; ext <;> simp [formula,n,wIn,RankFiveSharpThreeNormalize.normalize]
  · intro v w; rw [pull_formula m d ht ha]; ext <;> simp [formula,wIn,RankFiveSharpThreeNormalize.normalize]

theorem pull_generated (m:Mul K (Space K W))(d:Data K W)(hg:Generated m)(ha:d.a≠0):
    Generated (pull m (frame d ha)) := by
  let f:=frame d ha
  intro S he hs
  let T:=S.map f.toLinearMap
  have hfe:f e=e:=by ext <;> simp [f,frame,e]
  have heT:e∈T:=Submodule.mem_map.mpr ⟨e,he,hfe⟩
  have hc:∀x∈T,∀y∈T,m x y∈T:=by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩:=Submodule.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hy
    exact Submodule.mem_map.mpr ⟨pull m f u v,hs u hu v hv,pull_exact m f u v⟩
  have ht:=hg T heT hc
  apply top_unique
  intro x _
  have hfx:f x∈T:=by rw [ht]; exact Submodule.mem_top
  obtain ⟨y,hy,hxy⟩:=Submodule.mem_map.mp hfx
  have hey:y=x:=f.injective hxy
  exact hey ▸ hy

theorem scale_word (A B:Module.End K W)(a:K)(l:List Bool):
    word (a • A) B l=a^(l.count true) • word A B l:=by
  induction l with
  | nil => simp [word]
  | cons b t ih =>
    cases b
    · have hh:(false::t).count true=t.count true:=by simp
      rw [hh]
      change B*word (a • A) B t=a^(t.count true) • (B*word A B t)
      rw [ih]
      ext x
      simp [Module.End.mul_apply,LinearMap.smul_apply,map_smul]
    · have hh:(true::t).count true=t.count true+1:=by simp
      rw [hh]
      change (a • A)*word (a • A) B t=a^(t.count true+1) • (A*word A B t)
      rw [ih]
      ext x
      simp [Module.End.mul_apply,LinearMap.smul_apply,map_smul,smul_smul,pow_succ,mul_comm a]

/-- Actual original rank-five Table and Generated, no spectral or
normalization assumption. Every ≥6 A product vanishes for arbitrary
finite-dimensional stable square-zero W with quotient dimension one. -/
theorem original_six_words [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)(hThree:(3:K)≠0):
    ∀l:List Bool,6≤l.count true→word d.A d.B l=0:=by
  have han:=scalar_a_nonzero m d ht hg
  have hp:=rank_pad m weight hr
  have hA:=train_four_zero m d ht hTwo hp
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d ht hp
  let nd:=RankFiveSharpThreeNormalize.normalize d
  let nm:=pull m (frame d han)
  have hAn:FourZero nd.A:=by
    intro x
    simp [nd,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hA x]
  have hn:=normalized_six_words nm nd (pull_table m d ht han) (pull_generated m d hg han)
    rfl rfl hTwo hThree hAn q2 q1 q0 (normalize_relation d han q2 q1 q0 hc)
  intro l hl
  have hh:=hn l hl
  change word (d.a • d.A) d.B l=0 at hh
  rw [scale_word] at hh
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)

#print axioms pull_table
#print axioms pull_generated
#print axioms original_six_words
end RankFiveQ1NormalizeWords
