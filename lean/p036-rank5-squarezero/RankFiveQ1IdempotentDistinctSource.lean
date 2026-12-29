import RankFiveQ1IdempotentRestricted
import RankFiveQ1MinDistinctCoefficients

noncomputable section
namespace RankFiveQ1IdempotentDistinctSource
open RankFiveAffineRelation RankFiveQ1RestrictedCoefficients
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Coordinate reduction when the nonsemisimple root is exactly epsilon
and the other root is semisimple. No dimension restriction. The inputs
are actual root projections/linear maps in the next bridge. -/
theorem second_source (A B C D P Q:E)(r s:K)(hrs:r≠s)
    (u v wr ws t hr g k y:W)
    (hBu:B u=r • u)(hBv:B v=s • v)(hBw:B wr=r • wr-t)(hBs:B ws=s • ws)
    (hCu:C u=(r-s) • t)(hCv:C v=0)(hCw:C wr=(r-s) • hr-A t)(hCs:C ws=-(r-s) • y)
    (hDu:D u=0)(hDv:D v=0)(hDw:D wr=-(r-s) • t)(hDs:D ws=0)(hDt:D t=0)
    (hDA:∀x,D (A x)=0)
    (hA2u:A (A u)=A t+g)(hA2v:A (A v)=k)
    (hPhr:P hr=hr)(hPg:P g=g)(hPk:P k=0)(hPy:P y=0)
    (hQhr:Q hr=0)(hQg:Q g=0)(hQk:Q k=k)(hQy:Q y=y)
    (h2:D (B (wr+ws)+(r-1) • (wr+ws)+(2:K) • A (u+v))+
      C ((2:K) • B (u+v)-(u+v)+(wr+ws))+A (A (u+v))=0):
    (r-s) • hr+g=0 ∧ k=(r-s) • y:=by
  have hh: (r-s) • hr+g+k-(r-s) • y=0:=by
    have eq:=h2
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hBu,hBv,hBw,hBs,
      hCu,hCv,hCw,hCs,hDu,hDv,hDw,hDs,hDt,hDA,hA2u,hA2v] at eq
    linear_combination (norm:=module) eq
  have hp:=congrArg P hh
  have hq:=congrArg Q hh
  constructor
  · simpa [map_add,map_sub,map_smul,hPhr,hPg,hPk,hPy] using hp
  · exact sub_eq_zero.mp (by simpa [map_add,map_sub,map_smul,hQhr,hQg,hQk,hQy] using hq)

/-- Linear operator coefficient, not an unjustified assertion C*A=0
on generalized inputs. The nil shift t satisfies C t=0. -/
theorem linear_generalized (A B C:E)(r:K)(wr t:W)
    (hBw:B wr=r • wr-t)(hBt:B t=r • t)(hCt:C t=0)
    (hline:C (A wr+cross B r wr)=0):C (A wr)=0:=by
  have hx:cross B r wr=-(2*r-1) • t:=by
    rw [cross_apply]
    simp [map_add,map_sub,map_smul,hBw,hBt,smul_add,smul_sub,smul_smul] <;> module
  simpa [hx,map_add,map_smul,hCt] using hline

/-- After the true linear coefficient removes C A wr, the fourth
source coefficient separates the two remaining root paths. -/
theorem fourth_source (A B C P Q:E)(r s:K)
    (u v wr ws t ar as_:W)
    (hBw:B wr=r • wr-t)(hBs:B ws=s • ws)
    (hCAwr:C (A wr)=0)(hCAws:C (A ws)=0)
    (hA3u:A (A (A u))=0)(hA3v:A (A (A v))=0)(hA2t:A (A t)=0)
    (hA2wr:A (A wr)=ar)(hA2ws:A (A ws)=as_)
    (hPar:P ar=ar)(hQar:Q ar=0)(hPas:P as_=0)(hQas:Q as_=as_)
    (hr:2*r-1≠0)(hs:r+s-1≠0)
    (h4:C (A (wr+ws))+A (A (B (wr+ws)+(r-1) • (wr+ws)+(2:K) • A (u+v)))=0):
    ar=0 ∧ as_=0:=by
  have hh:(2*r-1) • ar+(r+s-1) • as_=0:=by
    have eq:=h4
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hBw,hBs,
      hCAwr,hCAws,hA3u,hA3v,hA2t,hA2wr,hA2ws] at eq
    linear_combination (norm:=module) eq
  have hp:=congrArg P hh
  have hq:=congrArg Q hh
  constructor
  · exact (smul_eq_zero.mp (by simpa [map_add,map_smul,hPar,hPas] using hp)).resolve_left hr
  · exact (smul_eq_zero.mp (by simpa [map_add,map_smul,hQar,hQas] using hq)).resolve_left hs

/-- When the other-root cross scalar is nonzero we already know
A^2 ws=0, so no need for r+s-1 nonzero. -/
theorem fourth_source_nonzero (A B C:E)(r s:K)
    (u v wr ws t:W)
    (hBw:B wr=r • wr-t)(hBs:B ws=s • ws)
    (hCAwr:C (A wr)=0)(hCAws:C (A ws)=0)
    (hA3u:A (A (A u))=0)(hA3v:A (A (A v))=0)(hA2t:A (A t)=0)(hA2ws:A (A ws)=0)
    (hr:2*r-1≠0)
    (h4:C (A (wr+ws))+A (A (B (wr+ws)+(r-1) • (wr+ws)+(2:K) • A (u+v)))=0):
    A (A wr)=0:=by
  have hh:(2*r-1) • A (A wr)=0:=by
    have eq:=h4
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hBw,hBs,hCAwr,hCAws,
      hA3u,hA3v,hA2t,hA2ws] at eq
    linear_combination (norm:=module) eq
  exact (smul_eq_zero.mp hh).resolve_left hr

#print axioms second_source
#print axioms linear_generalized
#print axioms fourth_source
#print axioms fourth_source_nonzero
end RankFiveQ1IdempotentDistinctSource