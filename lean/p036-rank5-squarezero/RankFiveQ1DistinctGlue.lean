import RankFiveQ1DistinctProjection
import RankFiveQ1RepeatedGlue
import RankFiveQ1DistinctPaths
import RankFiveQ1WordRuns

noncomputable section
namespace RankFiveQ1DistinctGlue
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1DistinctBlocks RankFiveQ1DistinctPaths
open RankFiveQ1RepeatedGlue RankFiveQ1WordRuns RankFiveQ1QuotientSquare
open RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem distinct_four_words [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)
    (hP:∀x,quad B (-(r+s)) (r*s) x=0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (l:List Bool)(hl:4≤l.count true):word A B l=0:=by
  let T:=pair B r s hrs hP
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let U:=P*A*Q
  let V:=Q*A*P
  let Y:=Q*A*Q
  let C:=crossLinear A B (-(r+s))
  let c1:K:=(r-ε)*(2*r-1)
  let c2:K:=(s-ε)*(2*s-1)
  have hA4:A*A*A*A=0:=by ext x; simpa [Module.End.mul_apply] using hA x
  have hpq:P+Q=1:=by ext x; exact T.sum x
  have hX(x:W):X x=P (A (P x)):=rfl
  have hU(x:W):U x=P (A (Q x)):=rfl
  have hV(x:W):V x=Q (A (P x)):=rfl
  have hY(x:W):Y x=Q (A (Q x)):=rfl
  have hPA(x:W):P (A x)=X x+U x:=by
    rw [hX,hU,←map_add,←map_add,T.sum]
  have hQA(x:W):Q (A x)=V x+Y x:=by
    rw [hV,hY,←map_add,←map_add,T.sum]
  have hPX(x:W):P (C x)=(r-s) • X x:=by
    change P ((crossLinear A B (-(r+s))) x)=_
    simp only [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,T.PB]
    have hPB:P (B (A x))=r • P (A x):=T.PB _
    rw [hPB,T.split x,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hPA,hX,hU]
    module
  have hQY(x:W):Q (C x)=(s-r) • Y x:=by
    change Q ((crossLinear A B (-(r+s))) x)=_
    simp only [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,T.QB]
    have hQB:Q (B (A x))=s • Q (A x):=T.QB _
    rw [hQB,T.split x,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hQA,hV,hY]
    module
  obtain ⟨h0,_,_⟩:=restricted_coefficients A B ε (-(r+s)) (r*s) hP ha
  have hcx(x:W):X (A x+cross B ε x)=0:=by
    have hh:=congrArg (fun f:E=>P (f x)) h0
    change P (C (A x+cross B ε x))=P (0:W) at hh
    rw [map_zero,hPX] at hh
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs)
  have hcy(x:W):Y (A x+cross B ε x)=0:=by
    have hh:=congrArg (fun f:E=>Q (f x)) h0
    change Q (C (A x+cross B ε x))=Q (0:W) at hh
    rw [map_zero,hQY] at hh
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs.symm)
  have hcross(x:W):cross B ε x=c1 • P x+c2 • Q x:=by
    calc
      _=cross B ε (P x+Q x):=by rw [T.sum]
      _=_:=by rw [map_add,cross_eigen B ε r (P x) (T.BP x),cross_eigen B ε s (Q x) (T.BQ x)]
  have hXP(x:W):X (P x)=X x:=by rw [hX,hX,T.PP]
  have hXQ(x:W):X (Q x)=0:=by rw [hX,T.PQ,map_zero,map_zero]
  have hYQ(x:W):Y (Q x)=Y x:=by rw [hY,hY,T.QQ]
  have hYP(x:W):Y (P x)=0:=by rw [hY,T.QP,map_zero,map_zero]
  have hx(x:W):X (A x)=-(c1 • X x):=by
    have hh:=hcx x
    rw [hcross,map_add,map_add,map_smul,map_smul,hXP,hXQ,smul_zero,add_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hy(x:W):Y (A x)=-(c2 • Y x):=by
    have hh:=hcy x
    rw [hcross,map_add,map_add,map_smul,map_smul,hYP,hYQ,smul_zero,zero_add] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hXU(x:W):X (U x)=0:=by rw [hU,hXP,hx,hXQ,smul_zero,neg_zero]
  have hYV(x:W):Y (V x)=0:=by rw [hV,hYQ,hy,hYP,smul_zero,neg_zero]
  have hXA:X*A=X*X:=by
    ext x
    change X (A x)=X (X x)
    calc
      _=X (P (A x)):=by rw [hXP]
      _=X (X x+U x):=by rw [hPA]
      _=_:=by rw [map_add,hXU,add_zero]
  have hYA:Y*A=Y*Y:=by
    ext x
    change Y (A x)=Y (Y x)
    calc
      _=Y (Q (A x)):=by rw [hYQ]
      _=Y (V x+Y x):=by rw [hQA]
      _=_:=by rw [map_add,hYV,zero_add]
  have hXX:X*X=-(sc c1*X):=by
    rw [←hXA]
    ext x
    simpa [sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,LinearMap.neg_apply] using hx x
  have hYY:Y*Y=-(sc c2*Y):=by
    rw [←hYA]
    ext x
    simpa [sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,LinearMap.neg_apply] using hy x
  have hXX0:X*X=0:=diagonal_square_zero A X (sc c1) hA4 hXA hXX
    (fun h z hz=>sc_cancel c1 (sc_nonzero c1 h) z hz)
  have hYY0:Y*Y=0:=diagonal_square_zero A Y (sc c2) hA4 hYA hYY
    (fun h z hz=>sc_cancel c2 (sc_nonzero c2 h) z hz)
  have hXA0:X*A=0:=hXA.trans hXX0
  have hYA0:Y*A=0:=hYA.trans hYY0
  have hAP:A*P*A=V*A:=by
    ext x
    change A (P (A x))=V (A x)
    calc
      _=P (A (P (A x)))+Q (A (P (A x))):=(T.sum _).symm
      _=X (A x)+V (A x):=rfl
      _=_:=by
        have hh:=congrArg (fun f:E=>f x) hXA0
        change X (A x)=0 at hh
        rw [hh,zero_add]
  have hAQ:A*Q*A=U*A:=by
    ext x
    change A (Q (A x))=U (A x)
    calc
      _=P (A (Q (A x)))+Q (A (Q (A x))):=(T.sum _).symm
      _=U (A x)+Y (A x):=rfl
      _=_:=by
        have hh:=congrArg (fun f:E=>f x) hYA0
        change Y (A x)=0 at hh
        rw [hh,add_zero]
  have hUU:U*U=0:=by
    ext x
    change P (A (Q (P (A (Q x)))))=0
    rw [T.QP,map_zero,map_zero]
  have hVV:V*V=0:=by
    ext x
    change Q (A (P (Q (A (P x)))))=0
    rw [T.PQ,map_zero,map_zero]
  have hPV:P*V=0:=by ext x; change P (Q (A (P x)))=0; exact T.PQ _
  have hPU:P*U=U:=by ext x; change P (P (A (Q x)))=P (A (Q x)); exact T.PP _
  have gate:=alternating_gate A P Q U V hpq hA4 hAP hAQ hVV hUU hPV hPU
  apply four_run_zero A B _ l hl
  intro i j k
  ext x
  have g(a b c:Bool):A ((if a then P else Q) (A ((if b then P else Q) (A ((if c then P else Q) (A x))))))=0:=by
    exact congrArg (fun f:E=>f x) (gate a b c)
  have gPPP:A (P (A (P (A (P (A x))))))=0:=g true true true
  have gPPQ:A (P (A (P (A (Q (A x))))))=0:=g true true false
  have gPQP:A (P (A (Q (A (P (A x))))))=0:=g true false true
  have gPQQ:A (P (A (Q (A (Q (A x))))))=0:=g true false false
  have gQPP:A (Q (A (P (A (P (A x))))))=0:=g false true true
  have gQPQ:A (Q (A (P (A (Q (A x))))))=0:=g false true false
  have gQQP:A (Q (A (Q (A (P (A x))))))=0:=g false false true
  have gQQQ:A (Q (A (Q (A (Q (A x))))))=0:=g false false false
  change A ((B^i) (A ((B^j) (A ((B^k) (A x))))))=0
  simp only [pair_pow B r s T,map_add,map_smul]
  -- local P,Q are the exact native projectors T.P,T.Q.
  change _=0
  simp [P,Q] at gPPP gPPQ gPQP gPQQ gQPP gQPQ gQQP gQQQ
  simp [gPPP,gPPQ,gPQP,gPQQ,gQPP,gQPQ,gQQP,gQQQ]

#print axioms distinct_four_words
end RankFiveQ1DistinctGlue
