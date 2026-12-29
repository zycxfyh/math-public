import RankFiveQ1GeneralizedProjection
import RankFiveQ1DistinctProjection
import RankFiveQ1RestrictedAlternating

noncomputable section
namespace RankFiveQ1GeneralizedRestrictedPair
open RankFiveAffineRelation RankFiveQ1GeneralizedProjection RankFiveQ1DistinctProjection
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
def K0 (B:E)(r s:K):Submodule K W:=LinearMap.ker (quad B (-(r+s)) (r*s))

theorem stableB (B:E)(r s:K):∀x∈K0 B r s,B x∈K0 B r s:=by
  intro x hx
  change quad B (-(r+s)) (r*s) x=0 at hx
  change quad B (-(r+s)) (r*s) (B x)=0
  rw [quad_commutes,hx,map_zero]

theorem stableP (B:E)(r s:K)(T:Projections B r s):∀x∈K0 B r s,T.P x∈K0 B r s:=by
  intro x hx
  have hJ:= (T.kernel x).mpr hx
  apply (T.kernel (T.P x)).mp
  have hh:=congrArg (fun f:E=>f x) T.JP
  change T.J (T.P x)=T.P (T.J x) at hh
  rw [hh,hJ,map_zero]

theorem stableQ (B:E)(r s:K)(T:Projections B r s):∀x∈K0 B r s,T.Q x∈K0 B r s:=by
  intro x hx
  have hJ:=(T.kernel x).mpr hx
  apply (T.kernel (T.Q x)).mp
  have hh:=congrArg (fun f:E=>f x) T.JQ
  change T.J (T.Q x)=T.Q (T.J x) at hh
  rw [hh,hJ,map_zero]

def restrictedPair (B:E)(r s:K)(T:Projections B r s):
    Pair (B.restrict (stableB B r s)) r s := by
  let S:=K0 B r s
  let Bs:=B.restrict (stableB B r s)
  let P:=T.P.restrict (stableP B r s T)
  let Q:=T.Q.restrict (stableQ B r s T)
  have hsum(x:S):P x+Q x=x:=by
    apply Subtype.val_injective
    change T.P x.1+T.Q x.1=x.1
    exact congrArg (fun f:E=>f x.1) T.sum
  have hsplit(x:S):Bs x=r • P x+s • Q x:=by
    apply Subtype.val_injective
    have hh:=congrArg (fun f:E=>f x.1) T.split
    change B x.1=r • T.P x.1+s • T.Q x.1+T.J x.1 at hh
    rw [(T.kernel x.1).mpr x.2,add_zero] at hh
    exact hh
  have hPP(x:S):P (P x)=P x:=by
    apply Subtype.val_injective
    exact congrArg (fun f:E=>f x.1) T.PP
  have hQQ(x:S):Q (Q x)=Q x:=by
    apply Subtype.val_injective
    exact congrArg (fun f:E=>f x.1) T.QQ
  have hPQ(x:S):P (Q x)=0:=by
    apply Subtype.val_injective
    exact congrArg (fun f:E=>f x.1) T.PQ
  have hQP(x:S):Q (P x)=0:=by
    apply Subtype.val_injective
    exact congrArg (fun f:E=>f x.1) T.QP
  have hBP(x:S):Bs (P x)=r • P x:=by rw [hsplit,hPP,hQP,smul_zero,add_zero]
  have hBQ(x:S):Bs (Q x)=s • Q x:=by rw [hsplit,hPQ,hQQ,smul_zero,zero_add]
  have hPB(x:S):P (Bs x)=r • P x:=by rw [hsplit,map_add,map_smul,map_smul,hPP,hPQ,smul_zero,add_zero]
  have hQB(x:S):Q (Bs x)=s • Q x:=by rw [hsplit,map_add,map_smul,map_smul,hQP,hQQ,smul_zero,zero_add]
  exact ⟨P,Q,hsum,hsplit,hPP,hPQ,hQP,hQQ,hBP,hBQ,hPB,hQB⟩

end RankFiveQ1GeneralizedRestrictedPair
