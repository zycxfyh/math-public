import P10NativePair
/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/
noncomputable section
namespace RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentPairAnnihilator RankFiveQ1IdempotentResonance
open Polynomial
open scoped BigOperators
variable {K V W:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Shared-root cancellation for arbitrary upper triangular blocks.
The guard is only on true lam-eigenvectors, not on a generalized
eigenspace, so repeated roots need no separate diagonalization. -/
theorem upper_shared(M:Module.End K V)(N:E)(link:W→ₗ[K]V)
    (lam:K)(S H:K[X])
    (hM:aeval M (S*(X-C lam))=0)
    (hN:aeval N ((X-C lam)*H)=0)
    (hC:∀y:W,N y=lam • y→aeval M S (link y)=0):
    aeval (upper M N link) (S*((X-C lam)*H))=0:=by
  let B:=upper M N link
  let π:=LinearMap.snd K V W
  let I:=LinearMap.inl K V W
  have hπ(x:V×W):π (B x)=N (π x):=rfl
  have hI(x:V):I (M x)=B (I x):=by ext <;> simp [B,upper,I,map_zero]
  apply LinearMap.ext
  intro x
  let z:=aeval B H x
  have hz:π z=aeval N H (π x):=intertwine_poly π B N hπ H x
  have hEig:N z.2=lam • z.2:=by
    have hh:=congrArg (fun f:E=>f (π x)) hN
    rw [map_mul,Module.End.mul_apply,←hz] at hh
    simpa [π,Algebra.algebraMap_eq_smul_one,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero] using hh
  have hStep:aeval B (X-C lam) z=I (M z.1-lam • z.1 +link z.2):=by
    apply Prod.ext
    · simp [B,upper,I,Algebra.algebraMap_eq_smul_one,LinearMap.sub_apply,
        LinearMap.smul_apply,Module.End.one_apply] <;> abel
    · simp [B,upper,I,Algebra.algebraMap_eq_smul_one,LinearMap.sub_apply,
        LinearMap.smul_apply,Module.End.one_apply,hEig]
  change aeval B (S*((X-C lam)*H)) x=0
  rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,hStep,
    ←intertwine_poly I M B hI S]
  have hm:=congrArg (fun f:Module.End K V=>f z.1) hM
  have hkill:aeval M S (M z.1-lam • z.1)=0:=by
    simpa [Algebra.algebraMap_eq_smul_one,map_mul,Module.End.mul_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply] using hm
  simp [map_add,hkill,hC z.2 hEig,I]

def leftQuot(a ε p1 p0:K):K[X]:=
  (X-C (a*ε))*(X^2+C (a*p1)*X+C (a^2*p0))

theorem left_factor(a ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0):
    quartic a c2 c1 c0=(X-C (a/2))*leftQuot a ε (c2+ε) (c1+ε*(c2+ε)):=by
  rw [quartic_factor a ε c2 c1 c0 hr]
  simp [scaledThree,leftQuot]
    <;> ring

/-- Exact cancellation across adjacent paired blocks j and j+1. -/
theorem adjacent_ann(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)
    (hOp:∀u:K,opValue T A ε (c2+ε) (c1+ε*(c2+ε)) u=0)(j:ℕ):
    let q:=2*ε
    aeval (upper (pairBlock T v q j) (pairBlock T v q (j+1))
      (connect A (q^j) w))
      (scaledThree (2*q^j) (c2+ε) (c1+ε*(c2+ε))*
       quartic (2*q^(j+1)) c2 c1 c0)=0:=by
  let q:=2*ε
  let a:=2*q^j
  let a':=2*q^(j+1)
  let lam:=q^(j+1)
  let S:=scaledThree a (c2+ε) (c1+ε*(c2+ε))
  let H:=leftQuot a' ε (c2+ε) (c1+ε*(c2+ε))
  have hlam: a*ε=lam:=by simp [a,lam,q,pow_succ] <;> ring
  have hlam':a'/2=lam:=by simp [a',lam] <;> field_simp [hTwo]
  have hM:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv j
  have hN:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv (j+1)
  have hRM:quartic a c2 c1 c0=S*(X-C lam):=by
    rw [quartic_factor a ε c2 c1 c0 hr,hlam]
  have hRN:quartic a' c2 c1 c0=(X-C lam)*H:=by
    rw [left_factor a' ε c2 c1 c0 hr,hlam']
  change aeval (upper (pairBlock T v q j) (pairBlock T v q (j+1))
    (connect A (q^j) w)) (S*quartic a' c2 c1 c0)=0
  rw [hRN]
  apply upper_shared
  · rw [←hRM];exact hM
  · rw [←hRN];exact hN
  · rintro ⟨s,y⟩ hEig
    have h1:=congrArg Prod.fst hEig
    have h2:=congrArg Prod.snd hEig
    have hqpow:lam≠0:=pow_ne_zero _ hq0
    have hs:s=0:=by
      have h3:lam*(q-1)*s=0:=by
        change q^(j+1+1)*s=lam*s at h1
        rw [pow_succ] at h1
        change lam*q*s=lam*s at h1
        linear_combination h1
      have hn:lam*(q-1)≠0:=mul_ne_zero hqpow (sub_ne_zero.mpr hq1)
      exact (mul_eq_zero.mp h3).resolve_left hn
    subst s
    have hy0:lam • ((2:K) • T y-y)=0:=by
      simp [pairBlock,pairOp,lower,scalarFeed,LinearMap.smul_apply,smul_sub,smul_smul,lam,q] at h2 ⊢
      linear_combination (norm:=module) h2
    have h2y: (2:K) • T y-y=0:=(smul_eq_zero.mp hy0).resolve_left hqpow
    have hhalf:(1/2:K)*2=1:=by field_simp [hTwo]
    have hy:T y=(1/2:K) • y:=by
      have hh:=congrArg (fun z:W=>(1/2:K) • z) h2y
      simp only [smul_sub,smul_smul,hhalf,one_smul,smul_zero,sub_eq_zero] at hh
      exact hh
    have hvA:=resonant_A T A ε (c2+ε) (c1+ε*(c2+ε)) hTwo hThree hOp y hy
    have hScaled:aeval (a • T) S (A y)=0:=
      scaled_source T (A y) a (c2+ε) (c1+ε*(c2+ε)) hTwo hvA
    let I:=LinearMap.inr K K W
    have hI(z:W):I ((a • T) z)=(pairBlock T v q j) (I z):=by
      apply Prod.ext <;> simp [a,I,pairBlock,pairOp,lower,scalarFeed,scalarEnd]
    have hC:connect A (q^j) w (0,y)=I (a • A y):=by
      apply Prod.ext <;> simp [a,I,connect]
    rw [hC,←intertwine_poly I _ _ hI S,map_smul,hScaled,smul_zero,map_zero]

/-- Associating the three native pairs leftwards preserves the actual
operator, and exposes the other adjacent diagonal block. -/
def assocPair:Pair K W×Pair K W×Pair K W→ₗ[K](Pair K W×Pair K W)×Pair K W where
  toFun x:=((x.1,x.2.1),x.2.2)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem assocPair_inj:Function.Injective (assocPair (K:=K) (W:=W)):=by
  intro x y h
  rcases x with ⟨a,b,c⟩;rcases y with ⟨a',b',c'⟩
  simp only [assocPair,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq] at h ⊢
  exact ⟨h.1.1,h.1.2,h.2⟩

def leftPairBlocks(A T:E)(q:K)(v w:W):Module.End K ((Pair K W×Pair K W)×Pair K W):=
  upper (upper (pairBlock T v q 0) (pairBlock T v q 1) (connect A 1 w))
    (pairBlock T v q 2) ((LinearMap.inr K (Pair K W) (Pair K W)).comp (connect A q w))

theorem assocPair_intertwine(A T:E)(q:K)(v w:W)(x:Pair K W×Pair K W×Pair K W):
    assocPair (pairBlocks A T q v w x)=leftPairBlocks A T q v w (assocPair x):=by
  ext <;> simp [assocPair,pairBlocks,leftPairBlocks,upper,connect,smul_eq_mul] <;> first | (ring; done) | module

def plenaryP10(q ε c2 c1 c0:K):K[X]:=
  scaledThree 2 (c2+ε) (c1+ε*(c2+ε))*
    scaledThree (2*q) (c2+ε) (c1+ε*(c2+ε))*quartic (2*q^2) c2 c1 c0

#print axioms upper_shared
#print axioms adjacent_ann
#print axioms assocPair_intertwine
end RankFiveQ1IdempotentTenAnnihilator
