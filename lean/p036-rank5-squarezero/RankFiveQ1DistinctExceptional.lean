import RankFiveQ1DistinctSeedAlgebra

noncomputable section
namespace RankFiveQ1DistinctExceptional
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1RestrictedAlternating RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem nonzero_root_square [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hc:r+s-1=0)
    (T:Pair B r s)(hP:∀x,quad B (-(r+s)) (r*s) x=0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hn:(r-ε)*(2*r-1)≠0) :
    ∀x,A (A (T.P x))=0 := by
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let Y:=Q*A*Q
  let C:=crossLinear A B (-(r+s))
  let δ:=r-s
  let c:K:=(r-ε)*(2*r-1)
  have hδ:δ≠0:=sub_ne_zero.mpr hrs
  obtain ⟨hXA,hYA,hAP,hAQ⟩:=restricted_alternating A B ε r s hrs T hP ha hA
  have hC(x:W):C x=δ • (X x-Y x):=by
    have hPA:P (A x)=X x+(P*A*Q) x:=by
      change P (A x)=P (A (P x))+P (A (Q x)); rw [←map_add,←map_add,T.sum]
    have hQA:Q (A x)=(Q*A*P) x+Y x:=by
      change Q (A x)=Q (A (P x))+Q (A (Q x)); rw [←map_add,←map_add,T.sum]
    have hAP:A (P x)=X x+(Q*A*P) x:=by
      change A (P x)=P (A (P x))+Q (A (P x)); exact (T.sum _).symm
    have hAQ:A (Q x)=(P*A*Q) x+Y x:=by
      change A (Q x)=P (A (Q x))+Q (A (Q x)); exact (T.sum _).symm
    have hD:A x=X x+(P*A*Q) x+(Q*A*P) x+Y x:=by
      rw [←T.sum (A x),hPA,hQA]; abel
    change B (A x)+A (B x)+(-(r+s)) • A x=_
    have h1:B (A x)=r • (X x+(P*A*Q) x)+s • ((Q*A*P) x+Y x):=by rw [T.split (A x),hPA,hQA]
    have h2:A (B x)=r • (X x+(Q*A*P) x)+s • ((P*A*Q) x+Y x):=by rw [T.split x,map_add,map_smul,map_smul,hAP,hAQ]
    have h3:(-(r+s)) • A x=(-(r+s)) • (X x+(P*A*Q) x+(Q*A*P) x+Y x):=congrArg (fun y:W=>(-(r+s)) • y) hD
    rw [h1,h2,h3]; dsimp only [δ]; module
  have hCA(x:W):C (A x)=0:=by
    have hx:X (A x)=0:=congrArg (fun f:E=>f x) hXA
    have hy:Y (A x)=0:=congrArg (fun f:E=>f x) hYA
    rw [hC,hx,hy,sub_zero,smul_zero]
  have hXP(x:W):X (P x)=X x:=by change P (A (P (P x)))=_;rw [T.PP]; rfl
  have hYP(x:W):Y (P x)=0:=by change Q (A (Q (P x)))=0;rw [T.QP,map_zero,map_zero]
  have hXX(x:W):X (X x)=0:=by
    have hx:X (A (P x))=0:=congrArg (fun f:E=>f (P x)) hXA
    change X (P (A (P x)))=0; rw [hXP,hx]
  have hYY(x:W):Y (Y x)=0:=by
    have hy:Y (A (Q x))=0:=congrArg (fun f:E=>f (Q x)) hYA
    change Y (Q (A (Q x)))=0
    have hYQ(y:W):Y (Q y)=Y y:=by change Q (A (Q (Q y)))=_;rw [T.QQ]; rfl
    rw [hYQ,hy]
  have hXY(x:W):X (Y x)=0:=by change P (A (P (Q (A (Q x)))))=0;rw [T.PQ,map_zero,map_zero]
  have hYX(x:W):Y (X x)=0:=by change Q (A (Q (P (A (P x)))))=0;rw [T.QP,map_zero,map_zero]
  have hCC(x:W):C (C x)=0:=by
    rw [hC (C x),hC x]
    simp only [map_smul,map_sub,hXX,hXY,hYX,hYY,sub_zero,smul_zero]
  obtain ⟨h0,h2,_⟩:=restricted_coefficients A B ε (-(r+s)) (r*s) hP ha
  have hroot(x:W):cross B ε (P x)=c • P x:=cross_eigen B ε r (P x) (T.BP x)
  have hX0(x:W):X x=0:=by
    have hh:=congrArg (fun f:E=>f (P x)) h0
    change C (A (P x)+cross B ε (P x))=0 at hh
    rw [map_add,hCA,hroot,map_smul,zero_add,hC (P x),hXP,hYP,sub_zero] at hh
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hn)).resolve_left hδ
  have hlin:affineLinear A B=(2:K) • C:=by
    ext x
    change (2:K) • (B (A x)+A (B x)-A x)=(2:K) • (B (A x)+A (B x)+(-(r+s)) • A x)
    have he:r+s=1:=sub_eq_zero.mp hc
    rw [he,neg_smul,one_smul,sub_eq_add_neg]
  intro x
  have hh:=congrArg (fun f:E=>f (P x)) h2
  change C (affineLinear A B (P x))+A (A (A (P x)+cross B ε (P x)))=0 at hh
  rw [hlin,LinearMap.smul_apply,map_smul,hCC,smul_zero,zero_add,map_add,map_add,hroot,map_smul,map_smul] at hh
  have hAp:P (A (P x))=0:=hX0 x
  have hfix:Q (A (P x))=A (P x):=by have h:=T.sum (A (P x)); rw [hAp,zero_add] at h; exact h
  have hzQ(y:W):Y (A y)=0:=congrArg (fun f:E=>f y) hYA
  have hhP:Q (A (A (P x)))=0:=by
    have h:=hzQ (P x)
    change Q (A (Q (A (P x))))=0 at h
    rw [hfix] at h
    exact h
  have h2P:P (A (A (P x)))=A (A (P x)):=by
    have h:=T.sum (A (A (P x))); rw [hhP,add_zero] at h; exact h
  have h3P:P (A (A (A (P x))))=0:=by
    have h:=hX0 (A (A (P x)))
    change P (A (P (A (A (P x)))))=0 at h
    rw [h2P] at h
    exact h
  have hp:=congrArg P hh
  rw [map_add,map_smul,map_zero,h3P,h2P,zero_add] at hp
  exact (smul_eq_zero.mp hp).resolve_left hn

#print axioms nonzero_root_square
end RankFiveQ1DistinctExceptional
