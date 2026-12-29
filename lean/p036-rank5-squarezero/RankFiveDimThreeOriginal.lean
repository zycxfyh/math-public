import RankFiveDimThreeAmbient
namespace RankFiveDimThreeOriginal
open RankFiveDimThreeAmbient RankFiveDimThreeStructural RankFiveGeneralBlock
open RankFiveAmbientRank
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]

/-- W is a native submodule of the weight-zero ideal. Every product of
two weight-zero elements belongs to W; W²=0; chosen generator e
stabilizes W. This does not assert that such W exists for every algebra. -/
structure Conditions (m:Mul K V) (ω:V →ₗ[K] K) (e:V)
    (S:Submodule K (LinearMap.ker ω)) : Prop where
  weight_e:ω e=1
  comm:∀x y,m x y=m y x
  baric:Baric m ω
  stable:∀w:S,∃v:S,m e w.1.1=v.1.1
  nsquare:∀x y:LinearMap.ker ω,∃v:S,m x.1 y.1=v.1.1
  wsquare:∀v w:S,m v.1.1 w.1.1=0
  gen:RankFiveDimThreeAmbient.Generated m e
  rank:RankAtMostFive m ω

set_option maxHeartbeats 400000 in
/-- Original ambient theorem over an algebraically closed field.
The coordinate decomposition is constructed from a native complement
of W in ker ω, not assumed as an extra algebraic premise. -/
theorem original_genetic_closed [IsAlgClosed K] [FiniteDimensional K V]
    (m:Mul K V) (ω:V →ₗ[K] K) (E:V) (S:Submodule K (LinearMap.ker ω))
    (h:Conditions m ω E S) (hd:Module.finrank K S≤3)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) :
    RankFiveCanonical.CanonicalBasis m ω E := by
  obtain ⟨T,hcomp⟩:=S.exists_isCompl
  let L:=split ω E h.weight_e T S hcomp.symm
  let M:=transport m L
  have hL (x:Space K T S) : L x=x.1 • E+x.2.1.1.1+x.2.2.1.1 :=
    split_apply ω E h.weight_e T S hcomp.symm x
  have he:L (RankFiveGeneralBlock.e:Space K T S)=E := by rw [hL]; simp [RankFiveGeneralBlock.e]
  have hw:∀x,ω (L x)=RankFiveGeneralBlock.weight x := by
    intro x
    have h1:ω x.2.1.1.1=0:=x.2.1.1.2
    have h2:ω x.2.2.1.1=0:=x.2.2.1.2
    rw [hL]
    simp [map_add,map_smul,smul_eq_mul,h.weight_e,h1,h2,RankFiveGeneralBlock.weight]
  have hW:∀w:S,L (wIn w)=w.1.1 := by
    intro w
    rw [hL]
    simp [wIn]
  have hm:RankFiveDimThreeStructural.Conditions M := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro x y
      apply L.injective
      rw [transport_apply,transport_apply,h.comm]
    · intro x y
      rw [←hw (M x y),transport_apply,h.baric,hw,hw]
    · intro w
      obtain ⟨v,hv⟩:=h.stable w
      refine ⟨v,L.injective ?_⟩
      rw [transport_apply,he,hW,hW,hv]
    · intro x y hx hy
      have hx':ω (L x)=0:=by rw [hw,hx]
      have hy':ω (L y)=0:=by rw [hw,hy]
      obtain ⟨v,hv⟩:=h.nsquare ⟨L x,hx'⟩ ⟨L y,hy'⟩
      refine ⟨v,L.injective ?_⟩
      rw [transport_apply,hW]
      exact hv
    · intro v w
      apply L.injective
      rw [transport_apply,hW,hW,map_zero,h.wsquare]
    · exact transport_generated m L E _ he h.gen
    · obtain ⟨r,hr,ht⟩:=h.rank
      refine ⟨r,hr,?_⟩
      apply (transport_train (C:=Space K T S) m ω (weight:Space K T S→ₗ[K] K) L hw r)
      exact ht
  have hflag:=RankFiveDimThreeGenetic.genetic_dim_three_closed M (data M)
    (actual_formula M hm) hm.gen hm.rank hd hTwo hThree
  exact RankFiveCanonical.flag_to_basis m ω E
    (flag_transport m ω weight E _ L he hw hflag)

#print axioms original_genetic_closed
end RankFiveDimThreeOriginal
