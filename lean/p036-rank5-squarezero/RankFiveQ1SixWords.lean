import RankFiveQ1DistinctGlue
import RankFiveQ1QuotientSquare

noncomputable section
namespace RankFiveQ1SixWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord 
open RankFiveQ1RepeatedGlue RankFiveQ1DistinctGlue RankFiveQ1QuotientSquare RankFiveQ1SpectralSquare
open RankFiveAmbientCoordinates RankFiveAmbientRank RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

theorem split_count (l:List Bool)(k:ℕ)(h:k≤l.count true):
    ∃p q:List Bool,l=p++q ∧ q.count true=k := by
  induction l with
  | nil =>
    have hk:k=0:=by simpa using h
    exact ⟨[],[],rfl,by simp [hk]⟩
  | cons b t ih =>
    by_cases ht:k≤t.count true
    · obtain ⟨p,q,he,hq⟩:=ih ht
      exact ⟨b::p,q,by simp [he],hq⟩
    · have he:(b::t).count true=k:=by
        cases b
        · simp at h; omega
        · have hh:(true::t).count true=t.count true+1:=by simp
          rw [hh] at h ⊢
          omega
      exact ⟨[],b::t,rfl,he⟩

theorem word_to_restrict (A B:Module.End K W)(S:Submodule K W)(hS:Stable A B S)
    (l:List Bool)(x:S):
    ((word (A.restrict hS.1) (B.restrict hS.2) l x:S):W)=word A B l x.1:=by
  induction l generalizing x with
  | nil => rfl
  | cons b t ih =>
    cases b
    · change B ((word (A.restrict hS.1) (B.restrict hS.2) t x:S):W)=B (word A B t x.1)
      rw [ih]
    · change A ((word (A.restrict hS.1) (B.restrict hS.2) t x:S):W)=A (word A B t x.1)
      rw [ih]

/-- Both native branches in the actual kernel of P(B), transported
through the ordinary Lean Submodule restriction. -/
theorem kernel_four_words [Infinite K] [IsAlgClosed K] [FiniteDimensional K W]
    (A B:Module.End K W)(ε p q:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (ha:Affine A B 1 ε p q)(hA:FourZero A)
    (l:List Bool)(hl:4≤l.count true)(x:W)(hx:quad B p q x=0):
    word A B l x=0 := by
  let S:=LinearMap.ker (quad B p q)
  have hS:Stable A B S:=by simpa [S] using kernel_stable A B 1 ε p q 0 (by simp) ha
  let As:=A.restrict hS.1
  let Bs:=B.restrict hS.2
  have hsP(z:S):quad Bs p q z=0:=by
    apply Subtype.val_injective
    change (quad Bs p q z).1=0
    have hz:quad B p q z.1=0:=z.2
    rw [quad_apply] at hz
    simpa [quad_apply,Bs,LinearMap.restrict_apply] using hz
  have hsa:Affine As Bs 1 ε p q:=restrict_affine A B S hS 1 ε p q ha
  have hsA:FourZero As:=restrict_four_zero A B S hS hA
  obtain ⟨r,s,hr,hs⟩:=split_quadratic p q
  have hz:word As Bs l=0:=by
    by_cases hrs:r=s
    · subst s
      have hp:p=-(2*r):=by rw [hr]; ring
      exact repeated_four_words As Bs ε r hTwo hThree (by simpa [hp,hs] using hsP)
        (by simpa [hp,hs] using hsa) hsA l hl
    · exact distinct_four_words As Bs ε r s hrs (by simpa [hr,hs] using hsP)
        (by simpa [hr,hs] using hsa) hsA l hl
  let z:S:=⟨x,hx⟩
  have he:=word_to_restrict A B S hS l z
  change (word As Bs l z).1=word A B l x at he
  rw [hz,LinearMap.zero_apply] at he
  exact he.symm

/-- Universal six-A annihilation, no dimension dependence and no
assumption of B/A commutation. -/
theorem six_words [Infinite K] [IsAlgClosed K] [FiniteDimensional K W]
    (A B:Module.End K W)(ε p q:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (ha:Affine A B 1 ε p q)(hA:FourZero A)
    (hp:∀x,quad B p q (quad B p q x)=0)
    (l:List Bool)(hl:6≤l.count true):word A B l=0 := by
  have h(x:W):quad B p q (A x)=-cross B ε (quad B p q x):=by
    have hh:=ha 0 x
    simp only [zero_smul,mul_zero,add_zero,one_smul,map_add,quad_cross_commutes] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hc(x:W):cross B ε (cross B ε (quad B p q x))=0:=image_cross_square A B ε p q h hA hp x
  obtain ⟨u,v,he,hv⟩:=split_count l 2 (by omega)
  have hu:4≤u.count true:=by rw [he,List.count_append,hv] at hl; omega
  ext x
  rw [he,word_append]
  change word A B u (word A B v x)=0
  exact kernel_four_words A B ε p q hTwo hThree ha hA u hu _ (two_A_image A B ε p q h hc v (by omega) x)

theorem normalized_six_words [Infinite K] [IsAlgClosed K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (ha:d.a=1)(hd0:d.d0=0)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hA:FourZero d.A)(q2 q1 q0:K)(hc:CubicRelation d q2 q1 q0):
    ∀l:List Bool,6≤l.count true→word d.A d.B l=0 := by
  let p:=q2+d.ε
  let q:=q1+d.ε*p
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have haf:Affine d.A d.B 1 d.ε p q:=by
    simpa [p,q,ha] using affine_of_coordinates d q2 q1 q0 hnon hc
  obtain ⟨hv,hy⟩:=first_coefficients d ha hd0 q2 q1 q0 hc
  have hp:=spectral_square m d ht hg hd0 p q haf hv hy
  exact six_words d.A d.B d.ε p q hTwo hThree haf hA hp

#print axioms word_to_restrict
#print axioms kernel_four_words
#print axioms six_words
#print axioms normalized_six_words
end RankFiveQ1SixWords
