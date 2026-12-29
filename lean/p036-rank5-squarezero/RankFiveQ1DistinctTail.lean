import RankFiveQ1DistinctNilPart
import RankFiveQ1SpectralSquare

noncomputable section
namespace RankFiveQ1DistinctTail
open RankFiveBlockModel RankFiveRelationBridge RankFiveAffineRelation
open RankFiveQ1SpectralSquare RankFiveQ1FullCoefficient RankFiveQ1GeneralizedProjection RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctNilPart RankFiveQ1FullBlocks
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Original normalized cubic relation supplies the three source
constraints; these are actual coefficients of the native vector polynomial. -/
theorem source_coefficients [Infinite K] [FiniteDimensional K W]
    (d:Data K W)(r s q2 q1 q0:K)(ha:d.a=1)(hd:d.d0=0)
    (hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s):
    quad d.B (-(r+s)) (r*s) d.v=0 ∧
    quad d.B (-(r+s)) (r*s) d.w0+crossLinear d.A d.B (-(r+s)) d.v=0 ∧
    quad d.B (-(r+s)) (r*s) (d.A d.w0)+
      crossLinear d.A d.B (-(r+s)) (d.B d.w0+(d.ε-1) • d.w0+(2:K) • d.A d.v)+
      d.A (d.A ((2:K) • d.B d.v-d.v+d.w0))=0 ∧
    d.A (d.A (d.A d.w0))=0 := by
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have h(t:K):∑i,t^i.val • tailCoeffs d (-(r+s)) (r*s) i=0:=by
    rw [tail_expand,←normalized_tail d ha hd t,←hp,←hq]
    exact quad_tail_zero d q2 q1 q0 hnon hc t 0
  have h0:quad d.B (-(r+s)) (r*s) d.v=0:=coefficients_zero _ h 0
  have h1:=coefficients_zero _ h 1
  have h3:=coefficients_zero _ h 3
  have h5:=coefficients_zero _ h 5
  have hBv:quad d.B (-(r+s)) (r*s) (d.B d.v)=0:=by rw [quad_commutes,h0,map_zero]
  have hh:quad d.B (-(r+s)) (r*s) d.w0+crossLinear d.A d.B (-(r+s)) d.v=0:=by
    change quad d.B (-(r+s)) (r*s) (y1 d)+mixed d (-(r+s)) d.v=0 at h1
    simp only [y1,map_add,map_sub,map_smul,h0,hBv,smul_zero,sub_zero,zero_add] at h1; exact h1
  refine ⟨h0,hh,?_,?_⟩
  · change quad d.B (-(r+s)) (r*s) (y3 d)+mixed d (-(r+s)) (y2 d)+d.A (d.A (y1 d))=0 at h3
    simpa [y1,y2,y3,mixed,crossLinear] using h3
  · exact h5

/-- The nil-part image of the actual quadratic seed is forced from
the first coefficient, not inferred from the upper-degree witness. -/
theorem nil_seed (A B:E)(r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(hv:quad B (-(r+s)) (r*s) v=0)
    (h:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0):
    T.P (T.J w)= -T.P (A (T.P v)) ∧ T.Q (T.J w)= -T.Q (A (T.Q v)) := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  have δ:r-s≠0:=sub_ne_zero.mpr hrs
  have hjv:J v=0:=(T.kernel v).mpr hv
  have hpq(x:W):P (Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have hqp(x:W):Q (P x)=0:=congrArg (fun f:E=>f x) T.QP
  have hpp(x:W):P (P x)=P x:=congrArg (fun f:E=>f x) T.PP
  have hqq(x:W):Q (Q x)=Q x:=congrArg (fun f:E=>f x) T.QQ
  rw [(nil_part B r s T hP2).2,hF.expansion] at h
  change (r-s) • (P (J w)-Q (J w))+((r-s) • (P (A (P v))-Q (A (Q v)))+A (J v))=0 at h
  rw [hjv,map_zero,add_zero] at h
  have h':(P (J w)-Q (J w))+(P (A (P v))-Q (A (Q v)))=0:=by
    rw [←smul_add] at h
    exact (smul_eq_zero.mp h).resolve_left δ
  have h1:=congrArg P h'
  have h2:=congrArg Q h'
  rw [map_add,map_sub,map_sub,hpp,hpq,hpp,hpq,sub_zero,sub_zero,map_zero] at h1
  rw [map_add,map_sub,map_sub,hqp,hqq,hqp,hqq,zero_sub,zero_sub,map_zero,←neg_add,neg_eq_zero] at h2
  exact ⟨eq_neg_of_add_eq_zero_left h1,eq_neg_of_add_eq_zero_left h2⟩

#print axioms source_coefficients
#print axioms nil_seed
end RankFiveQ1DistinctTail
