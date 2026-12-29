import RankFiveQ1MinDistinctFrame
import RankFiveQ1DistinctTail

noncomputable section
namespace RankFiveQ1MinDistinctCases
open RankFiveQ1GeneralizedProjection RankFiveQ1DistinctNilPart RankFiveQ1FullBlocks
open RankFiveQ1DistinctTail RankFiveQ1MinDistinctStructure RankFiveQ1MinDistinctFrame
open RankFiveQ1RestrictedCoefficients RankFiveQ1MinWordClosure RankFiveAffineRelation RankFiveInvariantTransfer
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

def swap (B:E)(r s:K)(T:Projections B r s):Projections B s r:={
  P:=T.Q,Q:=T.P,J:=T.J,sum:=by rw [add_comm,T.sum],
  PP:=T.QQ,QQ:=T.PP,PQ:=T.QP,QP:=T.PQ,
  split:=by rw [add_comm (s • T.Q) (r • T.P)];exact T.split,
  JP:=T.JQ,JQ:=T.JP,kernel:=by intro x;simpa [add_comm s r,mul_comm s r] using T.kernel x}

theorem projected_nil_zero (P J:E)(w:W)
    (h:∀x,P (J x)∈Submodule.span K {P (J w)})(hz:P (J w)=0):
    ∀x,P (J x)=0:=by
  intro x
  have hh:=h x
  rw [hz] at hh
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
  simpa using hc.symm

/-- No two nil roots can occur in dim W<=5. If neither projected
nil seed is nonzero, generation forces P (B)=0 on all of W. -/
theorem choose_one_root [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (v w:W)(gen:Gen A B v w)(hd:Module.finrank K W≤5)
    (hF:Facts A B r s T)(ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (hv:quad B (-(r+s)) (r*s) v=0)
    (hseed:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0):
    (∀x,quad B (-(r+s)) (r*s) x=0) ∨
      (T.P (T.J w)≠0∧∀x,T.Q (T.J x)=0) ∨
      (T.Q (T.J w)≠0∧∀x,T.P (T.J x)=0):=by
  have hjv: T.J v=0:=(T.kernel v).mpr hv
  have hJJ: T.J*T.J=0:=(nil_part B r s T hP2).1
  have hJA:T.J*A=0:=by ext x;exact (T.kernel _).mpr (hF.intoKernel x)
  obtain ⟨hpline,hqline⟩:=projected_nil_lines A B r s T v w gen hJA hJJ hjv
  obtain ⟨hp,hq⟩:=nil_seed A B r s hrs T hF hP2 v w hv hseed
  obtain ⟨hx,hy⟩:=diagonal_square_kernel A B ε r s hrs T hF ha hA
  have hx':T.P (A (T.P (T.J w)))=0:=by
    rw [hp,map_neg,map_neg,hx v hjv,neg_zero]
  have hy':T.Q (A (T.Q (T.J w)))=0:=by
    rw [hq,map_neg,map_neg,hy v hjv,neg_zero]
  by_cases hnp:T.P (T.J w)=0
  · have hP0:=projected_nil_zero T.P T.J w hpline hnp
    by_cases hnq:T.Q (T.J w)=0
    · left
      have hQ0:=projected_nil_zero T.Q T.J w hqline hnq
      intro x
      apply (T.kernel x).mp
      have hh:=congrArg (fun f:E=>f (T.J x)) T.sum
      simpa [LinearMap.add_apply,hP0,hQ0] using hh.symm
    · exact Or.inr (Or.inr ⟨hnq,hP0⟩)
  · by_cases hnq:T.Q (T.J w)=0
    · exact Or.inr (Or.inl ⟨hnp,projected_nil_zero T.Q T.J w hqline hnq⟩)
    · have hh:=two_nonzero_nil_parts A B r s T v w hjv hJJ hp hq hx' hy' hnp hnq
      omega

/-- Oriented nonsemisimple frame: the genuine nil root is r,
and the other component is absent, one-dimensional, or two-dimensional.
The r-eigenspace has dimension at least two and, if the other root
is present, at most three. -/
theorem dimensions [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (v w:W)(gen:Gen A B v w)(hd:Module.finrank K W≤5)
    (hF:Facts A B r s T)(ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (hv:quad B (-(r+s)) (r*s) v=0)
    (hseed:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0)
    (hnp:T.P (T.J w)≠0):
    let R:=LinearMap.range T.P
    let S:=R⊓LinearMap.ker T.J
    let U:=LinearMap.range T.Q
    R=S⊔Submodule.span K {T.P w} ∧
    (2≤Module.finrank K S) ∧
    (Module.finrank K S+1+Module.finrank K U≤5) := by
  have hjv: T.J v=0:=(T.kernel v).mpr hv
  have hJJ: T.J*T.J=0:=(nil_part B r s T hP2).1
  have hJA:T.J*A=0:=by ext x;exact (T.kernel _).mpr (hF.intoKernel x)
  obtain ⟨hpline,_⟩:=projected_nil_lines A B r s T v w gen hJA hJJ hjv
  have hJP:T.J (T.P w)=T.P (T.J w):=congrArg (fun f:E=>f w) T.JP
  obtain ⟨hframe,hdR⟩:=root_dimension T.P T.J T.PP T.JP w (fun h=>hnp (hJP.symm.trans h)) hpline
  obtain ⟨hs,_⟩:=nil_seed A B r s hrs T hF hP2 v w hv hseed
  have ht:T.P (A (T.P v))≠0:=by intro h;rw [h,neg_zero] at hs;exact hnp hs
  obtain ⟨hx,_⟩:=diagonal_square_kernel A B ε r s hrs T hF ha hA
  have hk:=kernel_two T.P T.J A v T.PP T.JP hjv (fun x=>congrArg (fun f:E=>f x) hJA) ht (hx v hjv)
  have hsum:=complementary_ranges T.P T.Q T.PP T.QQ T.PQ T.sum
  change LinearMap.range T.P=(LinearMap.range T.P⊓LinearMap.ker T.J)⊔Submodule.span K {T.P w} ∧
    2≤Module.finrank K ↥(LinearMap.range T.P⊓LinearMap.ker T.J) ∧
    Module.finrank K ↥(LinearMap.range T.P⊓LinearMap.ker T.J)+1+Module.finrank K (LinearMap.range T.Q)≤5
  exact ⟨hframe,hk,by omega⟩

#print axioms projected_nil_zero
#print axioms choose_one_root
#print axioms dimensions
end RankFiveQ1MinDistinctCases