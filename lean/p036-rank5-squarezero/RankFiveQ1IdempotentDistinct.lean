import RankFiveQ1IdempotentDistinctOriented
import RankFiveQ1IdempotentImage
import RankFiveQ1MinDistinctTwoDimBranch
import RankFiveQ1MinSingleRoot
import RankFiveQ1MinRepeatedDegree

noncomputable section
namespace RankFiveQ1IdempotentDistinct
open RankFiveQ1GeneralizedProjection RankFiveQ1FullBlocks RankFiveQ1DistinctNilPart
open RankFiveQ1MinDistinctCases RankFiveQ1MinDistinctRestricted RankFiveQ1MinWordClosure
open RankFiveQ1IdempotentImage RankFiveQ1MinDistinctStructure
open RankFiveQ1DistinctTail RankFiveQ1MinDistinctCoefficients RankFiveQ1DoubleWord
open RankFiveQ1RestrictedCoefficients RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1SpectralSquare
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem normalized_distinct_three_idempotent [Infinite K][FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hi:HasIdempotent m)(ha:d.a=1)(hd:d.d0=0)(hTwo:(2:K)≠0)(hA:FourZero d.A)
    (q2 q1 q0 r s:K)(hrs:r≠s)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0)∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0):=by
  have hnon:d.a≠0:=by rw [ha];exact one_ne_zero
  have haf:Affine d.A d.B 1 d.ε (-(r+s)) (r*s):=by
    have h:=affine_of_coordinates d q2 q1 q0 hnon hc
    rw [ha,hq,hp] at h;exact h
  obtain ⟨hv,hy⟩:=first_coefficients d ha hd q2 q1 q0 hc
  rw [hq,hp] at hv hy
  have hP2:=spectral_square m d ht hg hd (-(r+s)) (r*s) haf hv hy
  obtain ⟨T⟩:=construct d.B r s hrs hP2
  have hF:=full_blocks d.A d.B d.ε r s hrs hTwo T haf hA hP2
  obtain ⟨_,hseed,_,_⟩:=source_coefficients d r s q2 q1 q0 ha hd hc hp hq
  have cc:=all_source_coefficients d r s q2 q1 q0 ha hd hc hp hq
  have h2:=cc 2
  have h3:=cc 3
  have h4:=cc 4
  have h5:=cc 5
  change quad d.B (-(r+s)) (r*s) (y2 d)+mixed d (-(r+s)) (y1 d)+d.A (d.A d.v)=0 at h2
  change quad d.B (-(r+s)) (r*s) (y3 d)+mixed d (-(r+s)) (y2 d)+d.A (d.A (y1 d))=0 at h3
  change mixed d (-(r+s)) (y3 d)+d.A (d.A (y2 d))=0 at h4
  change d.A (d.A (d.A d.w0))=0 at h5
  have gen:Gen d.A d.B d.v d.w0:=fun U hU hvU hwU=>generated_W m d ht hg hd U hU hvU hwU
  obtain ⟨hs0,t0,himg⟩:=normalized_image m d ht ha hd hTwo hi
  have hε:2*d.ε-1≠0:=by intro he;apply hs0;linear_combination -he
  have hJJ:T.J*T.J=0:=(nil_part d.B r s T hP2).1
  have hJA:T.J*d.A=0:=by ext x;exact (T.kernel _).mpr (hF.intoKernel x)
  have hJv:T.J d.v=0:=(T.kernel _).mpr hv
  obtain ⟨hpLine,hqLine⟩:=projected_nil_lines d.A d.B r s T d.v d.w0 gen hJA hJJ hJv
  obtain ⟨hwp,hwq⟩:=nil_seed d.A d.B r s hrs T hF hP2 d.v d.w0 hv hseed
  obtain ⟨_,_,hnP,hnQ⟩:=restricted_facts d.A d.B d.ε r s hrs T hF haf hA
  let T':=swap d.B r s T
  have rootP(h:T.P (T.J d.w0)≠0):r=d.ε:=by
    have hh:(r-d.ε)*(2*r-1)=0:=by
      by_contra hne
      have hz:=hnP hne d.v hJv
      rw [hz,neg_zero] at hwp
      exact h hwp
    rcases mul_eq_zero.mp hh with hε'|half
    · exact sub_eq_zero.mp hε'
    · have hh:r=1/2:=by
        apply mul_left_cancel₀ hTwo
        rw [show (2:K)*(1/2)=1 from by field_simp [hTwo]]
        linear_combination half
      have hz:=half_nil_zero d.A d.B r s T hh d.v d.w0 t0 (1-2*d.ε) gen hJA hJJ hJv
        (by simpa [hh] using himg)
      exact False.elim (h (hz d.w0))
  have rootQ(h:T.Q (T.J d.w0)≠0):s=d.ε:=by
    have hh:(s-d.ε)*(2*s-1)=0:=by
      by_contra hne
      have hz:=hnQ hne d.v hJv
      rw [hz,neg_zero] at hwq
      exact h hwq
    rcases mul_eq_zero.mp hh with hε'|half
    · exact sub_eq_zero.mp hε'
    · have hh:s=1/2:=by
        apply mul_left_cancel₀ hTwo
        rw [show (2:K)*(1/2)=1 from by field_simp [hTwo]]
        linear_combination half
      have hz:=half_nil_zero d.A d.B s r T' hh d.v d.w0 t0 (1-2*d.ε) gen hJA hJJ hJv
        (by simpa [hh] using himg)
      exact False.elim (h (hz d.w0))
  by_cases hnP0:T.P (T.J d.w0)=0
  · have hP0:=projected_nil_zero T.P T.J d.w0 hpLine hnP0
    by_cases hnQ0:T.Q (T.J d.w0)=0
    · have hQ0:=projected_nil_zero T.Q T.J d.w0 hqLine hnQ0
      have hP':∀x,quad d.B (-(r+s)) (r*s) x=0:=by
        intro x
        apply (T.kernel x).mp
        have hh:=congrArg (fun f:E=>f (T.J x)) T.sum
        simpa [LinearMap.add_apply,hP0,hQ0] using hh.symm
      exact RankFiveQ1SemisimpleWords.normalized d r s q2 q1 q0 hrs hTwo ha hd hA hc hp hq hP'
    · have hs:=rootQ hnQ0
      have ha':Affine d.A d.B 1 s (-(s+r)) (s*r):=by
        have hh:=haf
        rw [add_comm r s,mul_comm r s] at hh
        simpa only [hs] using hh
      have hP2':∀x,quad d.B (-(s+r)) (s*r) (quad d.B (-(s+r)) (s*r) x)=0:=by simpa [add_comm s r,mul_comm s r] using hP2
      have HF':=full_blocks d.A d.B s s r hrs.symm hTwo T' ha' hA hP2'
      apply RankFiveQ1IdempotentDistinctOriented.oriented d.A d.B s r hrs.symm hTwo (by rwa [hs]) T'
        ha' hA HF' hP2' d.v d.w0 gen
      · simpa [add_comm s r,mul_comm s r] using hv
      · simpa [add_comm s r,mul_comm s r] using hseed
      · exact hP0
      · have hh:=h2
        rw [add_comm r s,mul_comm r s] at hh
        simpa only [hs,y1,y2,y3,mixed,crossLinear] using hh
      · have hh:=h4
        rw [add_comm r s] at hh
        simpa only [hs,y1,y2,y3,mixed,crossLinear] using hh
  · have hr:=rootP hnP0
    have hnQ0:T.Q (T.J d.w0)=0:=by
      by_contra hnQ
      exact hrs (hr.trans (rootQ hnQ).symm)
    have hQ0:=projected_nil_zero T.Q T.J d.w0 hqLine hnQ0
    apply RankFiveQ1IdempotentDistinctOriented.oriented d.A d.B r s hrs hTwo (by rwa [hr]) T
      (by simpa [hr] using haf) hA hF hP2 d.v d.w0 gen
    · exact hv
    · exact hseed
    · exact hQ0
    · simpa [hr,y1,y2,y3,mixed,crossLinear] using h2
    · simpa [hr,y1,y2,y3,mixed,crossLinear] using h4

#print axioms normalized_distinct_three_idempotent
end RankFiveQ1IdempotentDistinct