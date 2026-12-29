import RankFiveQ1GeneralizedRestrictedPair
import RankFiveQ1DistinctOneA
import RankFiveQ1FullCoefficient

noncomputable section
namespace RankFiveQ1FullBlocks
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1FullCoefficient
open RankFiveQ1RestrictedCoefficients RankFiveQ1GeneralizedProjection
open RankFiveQ1GeneralizedRestrictedPair RankFiveQ1DistinctOneA
open RankFiveQ1RestrictedAlternating RankFiveQ1RepeatedGlue
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

structure Facts (A B:E)(r s:K)(T:Projections B r s):Prop where
  intoKernel:∀x,quad B (-(r+s)) (r*s) (A x)=0
  expansion:crossLinear A B (-(r+s))=(r-s) • (T.P*A*T.P-T.Q*A*T.Q)+A*T.J
  CAA:crossLinear A B (-(r+s))*A*A=0
  AAC:A*A*crossLinear A B (-(r+s))=-( (r+s-1) • (A*A*A))
  tripleP:A*A*A*T.P*A=0
  tripleQ:A*A*A*T.Q*A=0

/-- Actual high coefficient + actual restricted diagonal annihilator
force both projected full four-A paths to vanish. No chosen Jordan
basis or computation certificate. -/
theorem full_blocks [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0):
    Facts A B r s T := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  let X:=P*A*P
  let Y:=Q*A*Q
  let U:=P*A*Q
  let V:=Q*A*P
  let C:=crossLinear A B (-(r+s))
  let δ:=r-s
  let c:=r+s-1
  have hδ:δ≠0:=sub_ne_zero.mpr hrs
  have hAin:=one_A_into_kernel A B ε r s hrs ha hA hP2
  have hJA:J*A=0:=by ext x; exact (T.kernel (A x)).mpr (hAin x)
  have hsum (x:W):P x+Q x=x:=congrArg (fun f:E=>f x) T.sum
  have hsplit (x:W): B x=r • P x+s • Q x+J x:=congrArg (fun f:E=>f x) T.split
  have hX(x:W):X x=P (A (P x)):=rfl
  have hY(x:W):Y x=Q (A (Q x)):=rfl
  have hU(x:W):U x=P (A (Q x)):=rfl
  have hV(x:W):V x=Q (A (P x)):=rfl
  have hPA(x:W):P (A x)=X x+U x:=by rw [hX,hU,←map_add,←map_add,hsum]
  have hQA(x:W):Q (A x)=V x+Y x:=by rw [hV,hY,←map_add,←map_add,hsum]
  have hAP(x:W):A (P x)=X x+V x:=by rw [hX,hV,hsum]
  have hAQ(x:W):A (Q x)=U x+Y x:=by rw [hU,hY,hsum]
  have hAdec(x:W):A x=X x+U x+V x+Y x:=by
    calc
      _=P (A x)+Q (A x):=(hsum _).symm
      _=_:=by rw [hPA,hQA]; abel
  have hC:C=δ • (X-Y)+A*J:=by
    ext x
    have hj:J (A x)=0:=congrArg (fun f:E=>f x) hJA
    change B (A x)+A (B x)+(-(r+s)) • A x=δ • (X x-Y x)+A (J x)
    have h1:B (A x)=r • (X x+U x)+s • (V x+Y x):=by rw [hsplit (A x),hj,add_zero,hPA,hQA]
    have h2:A (B x)=r • (X x+V x)+s • (U x+Y x)+A (J x):=by
      rw [hsplit x,map_add,map_add,map_smul,map_smul,hAP,hAQ]
    have h3:(-(r+s)) • A x=(-(r+s)) • (X x+U x+V x+Y x):=congrArg (fun y:W=>(-(r+s)) • y) (hAdec x)
    rw [h1,h2,h3]
    dsimp only [δ]
    module
  let S:=K0 B r s
  have hSA:∀x∈S,A x∈S:=fun x _=>hAin x
  let As:=A.restrict hSA
  let Bs:=B.restrict (stableB B r s)
  let T0:=restrictedPair B r s T
  have hS:Stable A B S:=⟨hSA,stableB B r s⟩
  have hsa:Affine As Bs 1 ε (-(r+s)) (r*s):=restrict_affine A B S hS 1 ε (-(r+s)) (r*s) ha
  have hsA:FourZero As:=restrict_four_zero A B S hS hA
  have hsP(z:S):quad Bs (-(r+s)) (r*s) z=0:=by
    apply Subtype.val_injective
    change (quad Bs (-(r+s)) (r*s) z).1=0
    have hz:quad B (-(r+s)) (r*s) z.1=0:=z.2
    rw [quad_apply] at hz
    simpa [quad_apply,Bs,LinearMap.restrict_apply] using hz
  obtain ⟨hXs,hYs,_,_⟩:=restricted_alternating As Bs ε r s hrs T0 hsP hsa hsA
  have hXAA:X*A*A=0:=by
    ext x
    let z:S:=⟨A x,hAin x⟩
    have hh:=congrArg (fun f:Module.End K S=>f z) hXs
    exact congrArg Subtype.val hh
  have hYAA:Y*A*A=0:=by
    ext x
    let z:S:=⟨A x,hAin x⟩
    have hh:=congrArg (fun f:Module.End K S=>f z) hYs
    exact congrArg Subtype.val hh
  have hCaa:C*A*A=0:=by
    ext x
    have hX0:X (A (A x))=0:=congrArg (fun f:E=>f x) hXAA
    have hY0:Y (A (A x))=0:=congrArg (fun f:E=>f x) hYAA
    have hJ0:J (A (A x))=0:=congrArg (fun f:E=>f (A x)) hJA
    change C (A (A x))=0
    rw [hC]
    change δ • (X (A (A x))-Y (A (A x)))+A (J (A (A x)))=0
    rw [hX0,hY0,hJ0,map_zero,sub_zero,smul_zero,add_zero]
  have hAAC:A*A*C=-(c • (A*A*A)):=by
    have hh:=cubic_coefficient A B ε r s hTwo ha
    change C*A*A+A*A*C+c • (A*A*A)=0 at hh
    rw [hCaa,zero_add] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hA3C:A*A*A*C=0:=by
    ext x
    have hh:=congrArg (fun f:E=>A (f x)) hAAC
    change A (A (A (C x)))=A (-(c • A (A (A x)))) at hh
    rw [map_neg,map_smul,hA,smul_zero,neg_zero] at hh
    exact hh
  have hXY:A*A*A*X=A*A*A*Y:=by
    ext x
    have hh:=congrArg (fun f:E=>f x) hA3C
    change A (A (A (C x)))=0 at hh
    rw [hC] at hh
    change A (A (A (δ • (X x-Y x)+A (J x))))=0 at hh
    rw [map_add,map_smul,map_sub,map_add,map_smul,map_sub,map_add,map_smul,map_sub,hA (J x),add_zero] at hh
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hδ)
  have hXP:X*P=X:=by ext x; change P (A (P (P x)))=P (A (P x)); rw [show P (P x)=P x from congrArg (fun f:E=>f x) T.PP]
  have hYP:Y*P=0:=by ext x; change Q (A (Q (P x)))=0; rw [show Q (P x)=0 from congrArg (fun f:E=>f x) T.QP,map_zero,map_zero]
  have hUP:U*P=0:=by ext x; change P (A (Q (P x)))=0; rw [show Q (P x)=0 from congrArg (fun f:E=>f x) T.QP,map_zero,map_zero]
  have hVP:V*P=V:=by ext x; change Q (A (P (P x)))=Q (A (P x)); rw [show P (P x)=P x from congrArg (fun f:E=>f x) T.PP]
  have hA3X:A*A*A*X=0:=by
    calc
      _=A*A*A*(X*P):=by rw [hXP]
      _=(A*A*A*X)*P:=by noncomm_ring
      _=(A*A*A*Y)*P:=by rw [hXY]
      _=A*A*A*(Y*P):=by noncomm_ring
      _=0:=by rw [hYP,mul_zero]
  have hA3Y:A*A*A*Y=0:=hXY.symm.trans hA3X
  have hA4:A*A*A*A=0:=by ext x; simpa [Module.End.mul_apply] using hA x
  have hAd:A=X+U+V+Y:=by ext x; exact hAdec x
  have hUV:A*A*A*U+A*A*A*V=0:=by
    calc
      _=A*A*A*(X+U+V+Y)-A*A*A*X-A*A*A*Y:=by noncomm_ring
      _=0:=by rw [←hAd,hA4,hA3X,hA3Y,sub_zero,sub_zero]
  have hA3V:A*A*A*V=0:=by
    have hh:=congrArg (fun f:E=>f*P) hUV
    have he:(A*A*A*U+A*A*A*V)*P=A*A*A*V:=by
      calc
        _=A*A*A*(U*P)+A*A*A*(V*P):=by noncomm_ring
        _=_:=by rw [hUP,hVP,mul_zero,zero_add]
    rw [he,zero_mul] at hh
    exact hh
  have hA3U:A*A*A*U=0:=by simpa [hA3V] using hUV
  have hAP':P*A=X+U:=by ext x; exact hPA x
  have hAQ':Q*A=V+Y:=by ext x; exact hQA x
  refine ⟨hAin,hC,hCaa,hAAC,?_,?_⟩
  · calc
      _=A*A*A*(P*A):=by noncomm_ring
      _=A*A*A*X+A*A*A*U:=by rw [hAP']; noncomm_ring
      _=0:=by rw [hA3X,hA3U,zero_add]
  · calc
      _=A*A*A*(Q*A):=by noncomm_ring
      _=A*A*A*V+A*A*A*Y:=by rw [hAQ']; noncomm_ring
      _=0:=by rw [hA3V,hA3Y,zero_add]

#print axioms full_blocks
end RankFiveQ1FullBlocks
