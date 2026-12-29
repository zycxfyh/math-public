import RankFiveQ1DistinctGlobalWords

noncomputable section
namespace RankFiveQ1DistinctNilPart
open RankFiveAffineRelation RankFiveQ1GeneralizedProjection
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem nil_part (B:E)(r s:K)(T:Projections B r s)
    (h2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0):
    T.J*T.J=0 ∧ quad B (-(r+s)) (r*s)=(r-s) • (T.P-T.Q)*T.J := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  have hBJ:B*J=J*B:=by
    rw [T.split]
    -- commuting scalar multiples in the native endomorphism ring.
    change (r • P+s • Q+J)*J=J*(r • P+s • Q+J); simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm]; rw [T.JP,T.JQ]
  have hJq(x:W):J (quad B (-(r+s)) (r*s) x)=quad B (-(r+s)) (r*s) (J x):=by
    have h(x:W):J (B x)=B (J x):=congrArg (fun f:E=>f x) hBJ.symm
    simp only [quad_apply,map_add,map_smul,h]
  have hJJ:J*J=0:=by
    ext x
    have hz:J (quad B (-(r+s)) (r*s) x)=0:=(T.kernel _).mpr (h2 x)
    rw [hJq] at hz
    exact (T.kernel (J x)).mpr hz
  refine ⟨hJJ,?_⟩
  ext x
  have sp(y:W):B y=r • P y+s • Q y+J y:=congrArg (fun f:E=>f y) T.split
  have pp(y:W):P (P y)=P y:=congrArg (fun f:E=>f y) T.PP
  have qq(y:W):Q (Q y)=Q y:=congrArg (fun f:E=>f y) T.QQ
  have pq(y:W):P (Q y)=0:=congrArg (fun f:E=>f y) T.PQ
  have qp(y:W):Q (P y)=0:=congrArg (fun f:E=>f y) T.QP
  have jp(y:W):J (P y)=P (J y):=congrArg (fun f:E=>f y) T.JP
  have jq(y:W):J (Q y)=Q (J y):=congrArg (fun f:E=>f y) T.JQ
  have jj(y:W):J (J y)=0:=congrArg (fun f:E=>f y) hJJ
  have sum(y:W):P y+Q y=y:=congrArg (fun f:E=>f y) T.sum
  have bh1:B (P x)=r • P x+P (J x):=by rw [sp,pp,qp,smul_zero,add_zero,jp]
  have bh2:B (Q x)=s • Q x+Q (J x):=by rw [sp,pq,qq,smul_zero,zero_add,jq]
  have bh3:B (J x)=r • P (J x)+s • Q (J x):=by rw [sp,jj,add_zero]
  have b2:B (B x)=r • (r • P x+P (J x))+s • (s • Q x+Q (J x))+
      (r • P (J x)+s • Q (J x)):=by rw [sp x,map_add,map_add,map_smul,map_smul,bh1,bh2,bh3]
  have hx:(r*s) • x=(r*s) • (P x+Q x):=by rw [sum]
  have hlin:(-(r+s)) • B x=(-(r+s)) • (r • P x+s • Q x+(P (J x)+Q (J x))):=by rw [sum,←sp x]
  rw [quad_apply,b2,hlin,hx]
  change _=(r-s) • (P (J x)-Q (J x))
  module

/-- Arbitrary powers on the whole generalized eigenspace are
a linear combination of the root projectors and their nil parts. -/
theorem power_split (B:E)(r s:K)(T:Projections B r s)(hJJ:T.J*T.J=0)
    (n:ℕ) : ∃a b c d:K,B^n=a • T.P+b • T.Q+c • (T.P*T.J)+d • (T.Q*T.J) := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  induction n with
  | zero =>
    refine ⟨1,1,0,0,?_⟩
    simp [T.sum]
  | succ n ih =>
    obtain ⟨a,b,c,d,hh⟩:=ih
    refine ⟨a*r,b*s,a+c*r,b+d*s,?_⟩
    rw [pow_succ,hh]
    apply LinearMap.ext
    intro x
    have sp(y:W):B y=r • P y+s • Q y+J y:=congrArg (fun f:E=>f y) T.split
    have pp(y:W):P (P y)=P y:=congrArg (fun f:E=>f y) T.PP
    have qq(y:W):Q (Q y)=Q y:=congrArg (fun f:E=>f y) T.QQ
    have pq(y:W):P (Q y)=0:=congrArg (fun f:E=>f y) T.PQ
    have qp(y:W):Q (P y)=0:=congrArg (fun f:E=>f y) T.QP
    have jp(y:W):J (P y)=P (J y):=congrArg (fun f:E=>f y) T.JP
    have jq(y:W):J (Q y)=Q (J y):=congrArg (fun f:E=>f y) T.JQ
    have jj(y:W):J (J y)=0:=congrArg (fun f:E=>f y) hJJ
    have hP:P (B x)=r • P x+P (J x):=by rw [sp,map_add,map_add,map_smul,map_smul,pp,pq,smul_zero,add_zero]
    have hQ:Q (B x)=s • Q x+Q (J x):=by rw [sp,map_add,map_add,map_smul,map_smul,qp,qq,smul_zero,zero_add]
    have hJ:J (B x)=r • P (J x)+s • Q (J x):=by rw [sp,map_add,map_add,map_smul,map_smul,jp,jq,jj,add_zero]
    change a • P (B x)+b • Q (B x)+c • P (J (B x))+d • Q (J (B x))=
      (a*r) • P x+(b*s) • Q x+(a+c*r) • P (J x)+(b+d*s) • Q (J x)
    rw [hP,hQ,hJ,map_add,map_smul,map_smul,pp,pq,smul_zero,add_zero,map_add,map_smul,map_smul,qp,qq,smul_zero,zero_add]
    module

#print axioms nil_part
#print axioms power_split
end RankFiveQ1DistinctNilPart
