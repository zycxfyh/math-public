import RankFiveQ1FullCoefficient
import RankFiveQ1QuotientSquare
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace RankFiveQ1GeneralizedProjection
open RankFiveAffineRelation RankFiveQ1RepeatedGlue RankFiveQ1QuotientSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- The idempotent is cubic Hermite interpolation, not Jordan normal
form. The nil part is explicit and its kernel is the actual quadratic
ker P(B). -/
structure Projections (B:E)(r s:K) where
  P:E
  Q:E
  J:E
  sum:P+Q=1
  PP:P*P=P
  QQ:Q*Q=Q
  PQ:P*Q=0
  QP:Q*P=0
  split:B=r • P+s • Q+J
  JP:J*P=P*J
  JQ:J*Q=Q*J
  kernel:∀x,J x=0↔quad B (-(r+s)) (r*s) x=0

/-- Scalar shift to M with eigenvalues 0,1. Q(M)=M²−M; Q(M)²=0
follows from the already proved actual P(B)²=0. -/
theorem construct (B:E)(r s:K)(hrs:r≠s)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0):
    Nonempty (Projections B r s) := by
  let δ:=r-s
  have hδ:δ≠0:=sub_ne_zero.mpr hrs
  let M:E:=δ⁻¹ • (B-s • 1)
  let R:E:=M*M-M
  have hM(x:W):δ • M x=B x-s • x:=by
    simp [M,LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
      smul_smul,mul_inv_cancel₀ hδ]
  have hR(x:W):δ^2 • R x=quad B (-(r+s)) (r*s) x:=by
    have hMM:δ^2 • M (M x)=B (B x-s • x)-s • (B x-s • x):=by
      calc
        _=δ • M (δ • M x):=by rw [map_smul,smul_smul,pow_two]
        _=_:=by rw [hM,hM]
    have hM1:δ^2 • M x=δ • (B x-s • x):=by rw [pow_two,←smul_smul,hM]
    change δ^2 • (M (M x)-M x)=_
    rw [smul_sub,hMM,hM1]
    simp only [map_sub,map_smul,smul_sub,smul_smul,quad_apply]
    dsimp [δ]
    module
  have hR2:R*R=0:=by
    ext x
    change R (R x)=0
    have hh:δ^2 • (δ^2 • R (R x))=0:=by
      rw [hR]
      rw [←map_smul,hR,hP2]
    have hz:= (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hδ)
    exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hδ)
  let P:E:=3*M*M-2*M*M*M
  let Q:E:=1-P
  let J0:E:=M-P
  have hPP:P*P=P:=by
    have he:P*P-P=(R*R)*(4*M*M-4*M-3):=by dsimp [P,R]; noncomm_ring
    rw [hR2,zero_mul] at he
    exact sub_eq_zero.mp he
  have hPQ:P*Q=0:=by
    calc
      _=P-P*P:=by dsimp [Q]; noncomm_ring
      _=0:=by rw [hPP,sub_self]
  have hQP:Q*P=0:=by
    calc
      _=P-P*P:=by dsimp [Q]; noncomm_ring
      _=0:=by rw [hPP,sub_self]
  have hQQ:Q*Q=Q:=by
    calc
      _=1-P-P+P*P:=by dsimp [Q]; noncomm_ring
      _=Q:=by rw [hPP]; dsimp [Q]; noncomm_ring
  have hJ0:J0=(2*M-1)*R:=by dsimp [J0,P,R]; noncomm_ring
  have hRfrom:R=(2*M-1)*J0:=by
    calc
      _=(2*M-1)*J0-4*(R*R):=by dsimp [J0,P,R]; noncomm_ring
      _=_:=by rw [hR2,mul_zero,sub_zero]
  have hJP0:J0*P=P*J0:=by dsimp [J0,P]; noncomm_ring
  have hJQ0:J0*Q=Q*J0:=by dsimp [J0,P,Q]; noncomm_ring
  let J:E:=δ • J0
  have hsplit:B=r • P+s • Q+J:=by
    ext x
    have hm:=hM x
    change B x=r • P x+s • (x-P x)+δ • (M x-P x)
    rw [smul_sub,smul_sub,hm]
    dsimp [δ]
    module
  have hJP:J*P=P*J:=by
    ext x
    have hh:=congrArg (fun T:E=>T x) hJP0
    simpa [J,Module.End.mul_apply,LinearMap.smul_apply,map_smul] using congrArg (fun z:W=>δ • z) hh
  have hJQ:J*Q=Q*J:=by
    ext x
    have hh:=congrArg (fun T:E=>T x) hJQ0
    simpa [J,Module.End.mul_apply,LinearMap.smul_apply,map_smul] using congrArg (fun z:W=>δ • z) hh
  refine ⟨⟨P,Q,J,?_,hPP,hQQ,hPQ,hQP,hsplit,hJP,hJQ,?_⟩⟩
  · dsimp [Q]; noncomm_ring
  · intro x
    constructor
    · intro hx
      have hj: J0 x=0:=(smul_eq_zero.mp hx).resolve_left hδ
      have hr:R x=0:=by rw [hRfrom,Module.End.mul_apply,hj,map_zero]
      rw [←hR,hr,smul_zero]
    · intro hx
      have hr:R x=0:=(smul_eq_zero.mp ((hR x).trans hx)).resolve_left (pow_ne_zero _ hδ)
      change δ • J0 x=0
      rw [hJ0,Module.End.mul_apply,hr,map_zero,smul_zero]

end RankFiveQ1GeneralizedProjection
