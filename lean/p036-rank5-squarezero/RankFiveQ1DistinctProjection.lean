import RankFiveQ1QuotientSquare
import RankFiveQ1RestrictedCoefficients

noncomputable section
namespace RankFiveQ1DistinctProjection
open RankFiveAffineRelation RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

structure Pair (B:E)(r s:K) where
  P:E
  Q:E
  sum:∀x,P x+Q x=x
  split:∀x,B x=r • P x+s • Q x
  PP:∀x,P (P x)=P x
  PQ:∀x,P (Q x)=0
  QP:∀x,Q (P x)=0
  QQ:∀x,Q (Q x)=Q x
  BP:∀x,B (P x)=r • P x
  BQ:∀x,B (Q x)=s • Q x
  PB:∀x,P (B x)=r • P x
  QB:∀x,Q (B x)=s • Q x

def pair (B:E)(r s:K)(hrs:r≠s)
    (hp:∀x,quad B (-(r+s)) (r*s) x=0):Pair B r s := by
  let P:E:=(r-s)⁻¹ • (B-s • 1)
  let Q:E:=1-P
  have hne:r-s≠0:=sub_ne_zero.mpr hrs
  have hPx(x:W):(r-s) • P x=B x-s • x:=by
    simp [P,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,smul_smul,mul_inv_cancel₀ hne]
  have hQ(x:W):Q x=x-P x:=rfl
  have hBP(x:W):B (P x)=r • P x:=by
    have he:B (B x-s • x)=r • (B x-s • x):=by
      apply sub_eq_zero.mp
      rw [←quad_factored B r s x]
      exact hp x
    simp [P,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,map_smul,he,smul_smul] <;> module
  have hPB(x:W):P (B x)=r • P x:=by
    have he:P (B x)=B (P x):=by
      simp [P,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,map_smul,map_sub]
    rw [he,hBP]
  have hsum(x:W):P x+Q x=x:=by rw [hQ]; abel
  have hsplit(x:W):B x=r • P x+s • Q x:=by
    rw [hQ]
    linear_combination (norm:=module) -hPx x
  have hPP(x:W):P (P x)=P x:=by
    have he:(r-s) • P (P x)=(r-s) • P x:=by
      rw [hPx,hBP,sub_smul]
    exact smul_right_injective W hne he
  have hPQ(x:W):P (Q x)=0:=by rw [hQ,map_sub,hPP,sub_self]
  have hQP(x:W):Q (P x)=0:=by rw [hQ,hPP,sub_self]
  have hQQ(x:W):Q (Q x)=Q x:=by rw [hQ (Q x),hPQ,sub_zero]
  have hBQ(x:W):B (Q x)=s • Q x:=by
    rw [hsplit (Q x),hPQ,hQQ,smul_zero,zero_add]
  have hQB(x:W):Q (B x)=s • Q x:=by
    rw [hsplit,map_add,map_smul,map_smul,hQP,hQQ,smul_zero,zero_add]
  exact ⟨P,Q,hsum,hsplit,hPP,hPQ,hQP,hQQ,hBP,hBQ,hPB,hQB⟩

theorem pair_pow (B:E)(r s:K)(d:Pair B r s)(n:ℕ)(x:W):
    (B^n) x=r^n • d.P x+s^n • d.Q x:=by
  induction n with
  | zero => simp [Module.End.one_apply,d.sum]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_add,map_smul,map_smul,d.BP,d.BQ,
      smul_smul,smul_smul,pow_succ,pow_succ]

#print axioms pair
#print axioms pair_pow
end RankFiveQ1DistinctProjection
