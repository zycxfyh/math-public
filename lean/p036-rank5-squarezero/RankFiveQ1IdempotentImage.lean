import RankFiveQ1MinUniversalWords
import RankFiveQ1IdempotentD0

noncomputable section
namespace RankFiveQ1IdempotentImage
open RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveBlockModel
open RankFiveQ1GeneralizedProjection RankFiveQ1MinDistinctStructure
open RankFiveQ1MinDistinctCases RankFiveQ1MinWordClosure
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

def HasIdempotent(m:Mul K (Space K W)):Prop:=
  ∃u:K,∃z:W,m (1,u,z) (1,u,z)=(1,u,z)

/-- Extract the actual normalized image constraint. Its scalar test rules
out epsilon=1/2. The scaling s=1-2epsilon matches existing repeated d0. -/
theorem normalized_image (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)
    (ha:d.a=1)(hd:d.d0=0)(hTwo:(2:K)≠0)(hi:HasIdempotent m):
    let s:=1-2*d.ε
    s≠0 ∧ ∃t:W,d.w0+(2*s) • d.v=
      (d.B-(1/2:K) • (1:E)) t+s⁻¹ • d.A t:=by
  dsimp
  let s:=1-2*d.ε
  obtain ⟨u,z,hz⟩:=hi
  rw [exact_product m d ht] at hz
  have hu:=congrArg (fun x:Space K W=>x.2.1) hz
  have hw:=congrArg (fun x:Space K W=>x.2.2) hz
  simp [formula,ha] at hu
  simp [formula,hd] at hw
  have hsu:s*u=1:=by dsimp [s];linear_combination -hu
  have hs:s≠0:=by intro hs;rw [hs,zero_mul] at hsu;exact zero_ne_one hsu
  have hui:u=s⁻¹:=by
    apply mul_left_cancel₀ hs
    rw [hsu,mul_inv_cancel₀ hs]
  have hsu2:s^2*(u+u)=2*s:=by rw [hui];field_simp [hs] <;> ring
  have hsu3:s^2*(u*u)=1:=by rw [hui];field_simp [hs]
  have hsu1:s^2*u=s:=by rw [hui];field_simp [hs]
  have hcoeff:s⁻¹*((-2:K)*s^2)= -2*s:=by field_simp [hs] <;> ring
  have hhalf:(1/2:K)*((-2:K)*s^2)=-s^2:=by field_simp [hTwo] <;> ring
  refine ⟨hs,(-2*s^2) • z,?_⟩
  have hh:=congrArg (fun x:W=>s^2 • x) hw
  simp only [smul_add,smul_smul,hsu2,hsu3,hsu1,one_smul] at hh
  change d.w0+(2*s) • d.v=
    (d.B-(1/2:K) • (1:E)) ((-2*s^2) • z)+s⁻¹ • d.A ((-2*s^2) • z)
  have hhalf' : ((-2:K)*s^2)*(1/2) = -s^2 := by rw [mul_comm]; exact hhalf
  have hb:(d.B-(1/2:K) • (1:E)) ((-2*s^2) • z)=(-2*s^2) • d.B z+s^2 • z:=by
    rw [map_smul]
    change (-2*s^2) • (d.B z-(1/2:K) • z)=_
    rw [smul_sub,smul_smul,hhalf',neg_smul,sub_neg_eq_add]
  have hc:s⁻¹ • d.A ((-2*s^2) • z)=(-2*s) • d.A z:=by
    rw [map_smul,smul_smul,hcoeff]
  rw [hb,hc] 
  linear_combination (norm:=module) hh

/-- Exact shifted/scaled d0 image, used by the small descending word
argument. No recalculation of existing coefficients. -/
theorem scaled_image (A B:E)(v w t:W)(s:K)(hs:s≠0)
    (hi:w+(2*s) • v=(B-(1/2:K) • (1:E)) t+s⁻¹ • A t):
    let a:=(s^2)⁻¹ • A
    let n:=s⁻¹ • (B-(1/2:K) • (1:E))
    let z:=s⁻¹ • w
    z+(2:K) • v=n t+a t:=by
  dsimp
  have h:=congrArg (fun x:W=>s⁻¹ • x) hi
  simp only [smul_add,smul_smul,LinearMap.smul_apply] at h ⊢
  have h1:s⁻¹*(2*s)=2:=by field_simp [hs]
  have h2:s⁻¹*s⁻¹=(s^2)⁻¹:=by field_simp [hs]
  rwa [h1,h2] at h

/-- The half-root has no genuine nil part if the actual normalized
idempotency image holds. P is the half-root projector here. -/
theorem half_nil_zero
    (A B:E)(r s:K)(T:Projections B r s)(hr:r=1/2)
    (v w t:W)(c:K)(gen:Gen A B v w)
    (hJA:T.J*A=0)(hJJ:T.J*T.J=0)(hv:T.J v=0)
    (hi:w+(2*c) • v=(B-r • (1:E)) t+c⁻¹ • A t):
    ∀x:W,T.P (T.J x)=0:=by
  have hi':=congrArg (fun x:W=>T.P (T.J x)) hi
  have hA(x:W):T.J (A x)=0:=congrArg (fun f:E=>f x) hJA
  have hJ2(x:W):T.J (T.J x)=0:=congrArg (fun f:E=>f x) hJJ
  have hJP(x:W):T.J (T.P x)=T.P (T.J x):=congrArg (fun f:E=>f x) T.JP
  have hJQ(x:W):T.J (T.Q x)=T.Q (T.J x):=congrArg (fun f:E=>f x) T.JQ
  have hPP(x:W):T.P (T.P x)=T.P x:=congrArg (fun f:E=>f x) T.PP
  have hPQ(x:W):T.P (T.Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have hB(x:W):B x=r • T.P x+s • T.Q x+T.J x:=congrArg (fun f:E=>f x) T.split
  have hz:T.P (T.J w)=0:=by
    simp [LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul,hv,hA,
      hB,hJP,hJQ,hPP,hPQ,hJ2] at hi'
    exact hi'
  have lines:∀x,T.P (T.J x)∈Submodule.span K {T.P (T.J w)}:=
    (projected_nil_lines A B r s T v w gen hJA hJJ hv).1
  exact projected_nil_zero T.P T.J w lines hz

#print axioms normalized_image
#print axioms scaled_image
#print axioms half_nil_zero
end RankFiveQ1IdempotentImage