import RankFiveQ1MinDistinctOneDimBranch
import RankFiveQ1MinDistinctTwoDimBranch
import RankFiveQ1MinSingleRoot
import RankFiveQ1MinRepeatedDegree

noncomputable section
namespace RankFiveQ1MinDistinctFinal
open RankFiveQ1GeneralizedProjection RankFiveQ1FullBlocks RankFiveQ1DistinctNilPart
open RankFiveQ1MinDistinctCases RankFiveQ1MinDistinctRestricted RankFiveQ1MinWordClosure
open RankFiveQ1MinDistinctOneDimBranch RankFiveQ1MinDistinctTwoDimBranch RankFiveQ1MinSingleRoot
open RankFiveQ1DistinctTail RankFiveQ1MinDistinctCoefficients RankFiveQ1DoubleWord
open RankFiveQ1RestrictedCoefficients RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1SpectralSquare
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem oriented [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hF:Facts A B r s T)(hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(gen:Gen A B v w)(hdim:Module.finrank K W≤5)
    (hv:quad B (-(r+s)) (r*s) v=0)
    (h1:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0)
    (hnp:T.P (T.J w)≠0)(hnq:∀x,T.Q (T.J x)=0)
    (h2:quad B (-(r+s)) (r*s) (B w+(ε-1) • w+(2:K) • A v)+crossLinear A B (-(r+s)) ((2:K) • B v-v+w)+A (A v)=0)
    (h3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s)) (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0)
    (h4:crossLinear A B (-(r+s)) (A w)+A (A (B w+(ε-1) • w+(2:K) • A v))=0)
    (h5:A (A (A w))=0):
    (∀l:List Bool,3≤l.count true→word A B l=0)∧
    (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  have hjv: T.J v=0:=(T.kernel v).mpr hv
  obtain ⟨hp,hq⟩:=nil_seed A B r s hrs T hF hP2 v w hv h1
  obtain ⟨hR,hk,hd⟩:=dimensions A B ε r s hrs T v w gen hdim hF ha hA hP2 hv h1 hnp
  have hYv:T.Q (A (T.Q v))=0:=by rw [hnq] at hq; exact neg_eq_zero.mp hq.symm
  have hJJ: T.J*T.J=0:=(nil_part B r s T hP2).1
  have hJA:T.J*A=0:=by ext x;exact (T.kernel _).mpr (hF.intoKernel x)
  by_cases hQ:T.Q=0
  · have hP:T.P=1:=by have hh:=T.sum;rw [hQ,add_zero] at hh;exact hh
    have hB:B=r • 1+T.J:=by have hh:=T.split; rwa [hP,hQ,smul_zero,add_zero] at hh
    obtain ⟨hx,_,_,_⟩:=restricted_facts A B ε r s hrs T hF ha hA
    have hAK(x:W)(hxj:T.J x=0):A (A x)=0:=by simpa [hP] using hx x hxj
    have hC:crossLinear A B (-(r+s))=(r-s) • A+A*T.J:=by rw [hF.expansion,hP,hQ];simp
    have hw:T.J w=-A v:=by simpa [hP] using hp
    have hD:quad B (-(r+s)) (r*s)=(r-s) • T.J:=by rw [(nil_part B r s T hP2).2,hP,hQ];simp
    rw [hD] at h2
    exact one_actual_root_words A B T.J (crossLinear A B (-(r+s))) ε r s hrs hB hJA hJJ hAK hC v w hjv hw h2
  · have hpos:0<Module.finrank K (LinearMap.range T.Q):=by
      apply Nat.pos_of_ne_zero
      intro h0
      have hb:LinearMap.range T.Q=⊥:=Submodule.finrank_eq_zero.mp h0
      apply hQ;ext x
      have hh:T.Q x∈LinearMap.range T.Q:=⟨x,rfl⟩
      rw [hb,Submodule.mem_bot] at hh
      exact hh
    by_cases hdQ:Module.finrank K (LinearMap.range T.Q)≤1
    · exact branch_41 A B ε r s hrs T ha hA hF hP2 v w hjv hp hnp hnq hQ hR (by omega) hdQ h2 h3 h4 h5
    · exact branch_32 A B ε r s hrs hTwo T ha hA hF hP2 v w hjv hp hnp hYv hnq hR (by omega) (by omega) h2 h3 h4 h5

/-- Every normalized distinct chosen tail in dimension at most five. -/
theorem normalized_distinct_three [Infinite K][FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hdim:Module.finrank K W≤5)(ha:d.a=1)(hd:d.d0=0)(hTwo:(2:K)≠0)(hA:FourZero d.A)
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
  rcases choose_one_root d.A d.B d.ε r s hrs T d.v d.w0 gen hdim hF haf hA hP2 hv hseed with hP|⟨hnp,hnq⟩|⟨hnp,hnq⟩
  · exact RankFiveQ1SemisimpleWords.normalized d r s q2 q1 q0 hrs hTwo ha hd hA hc hp hq hP
  · exact oriented d.A d.B d.ε r s hrs hTwo T haf hA hF hP2 d.v d.w0 gen hdim hv hseed hnp hnq h2 h3 h4 h5
  · let T':=swap d.B r s T
    have ha':Affine d.A d.B 1 d.ε (-(s+r)) (s*r):=by simpa [add_comm s r,mul_comm s r] using haf
    have hP2':∀x,quad d.B (-(s+r)) (s*r) (quad d.B (-(s+r)) (s*r) x)=0:=by simpa [add_comm s r,mul_comm s r] using hP2
    have HF':=full_blocks d.A d.B d.ε s r hrs.symm hTwo T' ha' hA hP2'
    apply oriented d.A d.B d.ε s r hrs.symm hTwo T' ha' hA HF' hP2' d.v d.w0 gen hdim
    · simpa [add_comm s r,mul_comm s r] using hv
    · simpa [add_comm s r,mul_comm s r] using hseed
    · exact hnp
    · exact hnq
    · simpa only [add_comm s r,mul_comm s r,y1,y2,y3,mixed,crossLinear] using h2
    · simpa only [add_comm s r,mul_comm s r,y1,y2,y3,mixed,crossLinear] using h3
    · simpa only [add_comm s r,mul_comm s r,y1,y2,y3,mixed,crossLinear] using h4
    · exact h5

#print axioms oriented
#print axioms normalized_distinct_three
end RankFiveQ1MinDistinctFinal