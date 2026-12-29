import RankFiveQ1DistinctGlue

noncomputable section
namespace RankFiveQ1RestrictedAlternating
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1DistinctBlocks RankFiveQ1RepeatedGlue RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- The diagonal annihilator and alternating two-step maps are the
local facts needed to improve the global exponent. They expose rather
than assume the true restricted affine coefficient obligation. -/
theorem restricted_alternating [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Pair B r s)
    (hP:∀x,quad B (-(r+s)) (r*s) x=0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A) :
    let P:=T.P
    let Q:=T.Q
    let X:=P*A*P
    let Y:=Q*A*Q
    let U:=P*A*Q
    let V:=Q*A*P
    X*A=0 ∧ Y*A=0 ∧ A*P*A=V*A ∧ A*Q*A=U*A := by
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let Y:=Q*A*Q
  let U:=P*A*Q
  let V:=Q*A*P
  let C:=crossLinear A B (-(r+s))
  let δ:=r-s
  let c1:K:=(r-ε)*(2*r-1)
  let c2:K:=(s-ε)*(2*s-1)
  have hpq:P+Q=1:=by ext x; exact T.sum x
  have hXP:X*P=X:=by ext x; change P (A (P (P x)))=P (A (P x)); rw [T.PP]
  have hXQ:X*Q=0:=by ext x; change P (A (P (Q x)))=0; rw [T.PQ,map_zero,map_zero]
  have hYQ:Y*Q=Y:=by ext x; change Q (A (Q (Q x)))=Q (A (Q x)); rw [T.QQ]
  have hYP:Y*P=0:=by ext x; change Q (A (Q (P x)))=0; rw [T.QP,map_zero,map_zero]
  have hPX:P*C=δ • X:=by
    ext x
    have hPA:P (A x)=X x+U x:=by
      change P (A x)=P (A (P x))+P (A (Q x))
      rw [←map_add,←map_add,T.sum]
    change P ((crossLinear A B (-(r+s))) x)=_
    simp only [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    have hPB:P (B (A x))=r • P (A x):=T.PB _
    rw [hPB,T.split x,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hPA]
    change _=δ • P (A (P x))
    dsimp [δ,X,U]
    module
  have hQY:Q*C=(-δ) • Y:=by
    ext x
    have hQA:Q (A x)=V x+Y x:=by
      change Q (A x)=Q (A (P x))+Q (A (Q x))
      rw [←map_add,←map_add,T.sum]
    change Q ((crossLinear A B (-(r+s))) x)=_
    simp only [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    have hQB:Q (B (A x))=s • Q (A x):=T.QB _
    rw [hQB,T.split x,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hQA]
    change _=(-δ) • Q (A (Q x))
    dsimp [δ,Y,V]
    module
  obtain ⟨h0,_,_⟩:=restricted_coefficients A B ε (-(r+s)) (r*s) hP ha
  have hx0(x:W):X (A x+cross B ε x)=0:=by
    have hh:=congrArg (fun f:E=>P (f x)) h0
    change (P*C) (A x+cross B ε x)=P (0:W) at hh
    rw [hPX,LinearMap.smul_apply,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hrs)
  have hy0(x:W):Y (A x+cross B ε x)=0:=by
    have hh:=congrArg (fun f:E=>Q (f x)) h0
    change (Q*C) (A x+cross B ε x)=Q (0:W) at hh
    rw [hQY,LinearMap.smul_apply,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hrs))
  have hc:cross B ε=c1 • P+c2 • Q:=by
    ext x
    change cross B ε x=c1 • P x+c2 • Q x
    calc
      _=cross B ε (P x+Q x):=by rw [T.sum]
      _=_:=by rw [map_add,cross_eigen B ε r (P x) (T.BP x),cross_eigen B ε s (Q x) (T.BQ x)]
  have hXA:X*A=-(sc c1*X):=by
    ext x
    have hh:=hx0 x
    rw [hc,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_add,map_smul,map_smul] at hh
    change X (A x)+(c1 • (X*P) x+c2 • (X*Q) x)=0 at hh
    rw [hXP,hXQ,LinearMap.zero_apply,smul_zero,add_zero] at hh
    simpa [sc,Module.End.mul_apply] using eq_neg_of_add_eq_zero_left hh
  have hYA:Y*A=-(sc c2*Y):=by
    ext x
    have hh:=hy0 x
    rw [hc,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_add,map_smul,map_smul] at hh
    change Y (A x)+(c1 • (Y*P) x+c2 • (Y*Q) x)=0 at hh
    rw [hYP,hYQ,LinearMap.zero_apply,smul_zero,zero_add] at hh
    simpa [sc,Module.End.mul_apply] using eq_neg_of_add_eq_zero_left hh
  have hXaq:X*A*Q=0:=by rw [hXA]; calc
    _=-(sc c1*(X*Q)):=by noncomm_ring
    _=0:=by rw [hXQ,mul_zero,neg_zero]
  have hYap:Y*A*P=0:=by rw [hYA]; calc
    _=-(sc c2*(Y*P)):=by noncomm_ring
    _=0:=by rw [hYP,mul_zero,neg_zero]
  have hXA2:X*A=X*X:=by
    calc
      _=X*A*(P+Q):=by rw [hpq,mul_one]
      _=X*A*P+X*A*Q:=by noncomm_ring
      _=X*A*P:=by rw [hXaq,add_zero]
      _=(X*P)*A*P:=by rw [hXP]
      _=X*X:=by dsimp [X]; noncomm_ring
  have hYA2:Y*A=Y*Y:=by
    calc
      _=Y*A*(P+Q):=by rw [hpq,mul_one]
      _=Y*A*P+Y*A*Q:=by noncomm_ring
      _=Y*A*Q:=by rw [hYap,zero_add]
      _=(Y*Q)*A*Q:=by rw [hYQ]
      _=Y*Y:=by dsimp [Y]; noncomm_ring
  have hA4:A*A*A*A=0:=by ext x; simpa [Module.End.mul_apply] using hA x
  have hXX:X*X=0:=diagonal_square_zero A X (sc c1) hA4 hXA2 (hXA2.symm.trans hXA)
    (fun h z hz=>sc_cancel c1 (sc_nonzero c1 h) z hz)
  have hYY:Y*Y=0:=diagonal_square_zero A Y (sc c2) hA4 hYA2 (hYA2.symm.trans hYA)
    (fun h z hz=>sc_cancel c2 (sc_nonzero c2 h) z hz)
  have hx:X*A=0:=hXA2.trans hXX
  have hy:Y*A=0:=hYA2.trans hYY
  refine ⟨hx,hy,?_,?_⟩
  · calc
      _=(P+Q)*A*P*A:=by rw [hpq,one_mul]
      _=X*A+V*A:=by dsimp [X,V]; noncomm_ring
      _=_:=by rw [hx,zero_add]
  · calc
      _=(P+Q)*A*Q*A:=by rw [hpq,one_mul]
      _=U*A+Y*A:=by dsimp [U,Y]; noncomm_ring
      _=_:=by rw [hy,add_zero]

end RankFiveQ1RestrictedAlternating
