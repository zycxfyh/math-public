import P10NativeLocalAlgebra
/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/
noncomputable section
namespace RankFiveQ1IdempotentPairAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1DoubleWord Polynomial
open scoped BigOperators
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

abbrev Pair(K W:Type*) := K×W

def scalarFeed(a:K)(v:W):K→ₗ[K]W where
  toFun s:=(a*s) • v
  map_add' x y:=by simp [mul_add,add_smul]
  map_smul' c x:=by simp [smul_eq_mul,smul_smul] <;> module

def pairOp (T:E)(v:W)(a lam:K):Module.End K (Pair K W):=
  lower (scalarEnd lam) (a • T) (scalarFeed a v)

/-- A scalar-to-W feed loses its usual extra linear annihilator factor
when the source satisfies the reduced polynomial. -/
theorem pair_ann(T:E)(v:W)(a lam:K)(S:K[X])
    (hA:aeval (a • T) (S*(X-C lam))=0)
    (hv:aeval (a • T) S v=0):
    aeval (pairOp T v a lam) (S*(X-C lam))=0:=by
  let G:E:=a • T
  let L:=pairOp T v a lam
  let I:=LinearMap.inr K K W
  have hI(y:W):I (G y)=L (I y):=by
    ext <;> simp [I,G,L,pairOp,lower,scalarEnd,scalarFeed]
  have hStep(x:Pair K W):aeval L (X-C lam) x=
      I ((a*x.1) • v+G x.2-lam • x.2):=by
    apply Prod.ext
    · simp [L,I,pairOp,lower,scalarEnd,Algebra.algebraMap_eq_smul_one,
        LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,smul_eq_mul]
    · simp [L,I,G,pairOp,lower,scalarFeed,Algebra.algebraMap_eq_smul_one,
        LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply] <;> abel
  apply LinearMap.ext
  intro x
  change aeval L (S*(X-C lam)) x=0
  rw [map_mul,Module.End.mul_apply,hStep,←intertwine_poly I G L hI S]
  have hh:=congrArg (fun f:E=>f x.2) hA
  simp [G,map_mul,Module.End.mul_apply,Algebra.algebraMap_eq_smul_one,
    LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply] at hh
  have hS:aeval G S (G x.2-lam • x.2)=0:=by
    simpa [G] using hh
  rw [show (a*x.1) • v+G x.2-lam • x.2=(a*x.1) • v+(G x.2-lam • x.2) by abel]
  simp [map_add,map_smul,G,hv,hS,I]
  exact hh

theorem quartic_factor(a ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0):
    quartic a c2 c1 c0=
      scaledThree a (c2+ε) (c1+ε*(c2+ε))*(X-C (a*ε)):=by
  have hc0:c0= -ε*(c1+ε*(c2+ε)):=by linear_combination hr
  rw [hc0]
  simp [quartic,scaledThree,map_add,map_mul,map_neg,map_pow] <;> ring

theorem pair_quartic(T:E)(v:W)(a ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)(hTwo:(2:K)≠0)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0):
    aeval (pairOp T v a (a*ε)) (quartic a c2 c1 c0)=0:=by
  rw [quartic_factor a ε c2 c1 c0 hr]
  apply pair_ann
  · rw [←quartic_factor a ε c2 c1 c0 hr]
    exact quartic_ann T a c2 c1 c0 ht
  · exact scaled_source T v a (c2+ε) (c1+ε*(c2+ε)) hTwo hv

def pairBlock(T:E)(v:W)(q:K)(j:ℕ):Module.End K (Pair K W):=
  pairOp T v (2*q^j) (q^(j+1))

theorem pairBlock_ann(T:E)(v:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)(hTwo:(2:K)≠0)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)(j:ℕ):
    aeval (pairBlock T v (2*ε) j) (quartic (2*(2*ε)^j) c2 c1 c0)=0:=by
  unfold pairBlock
  have hlam:(2*ε)^(j+1)=2*(2*ε)^j*ε:=by rw [pow_succ];ring
  rw [hlam]
  exact pair_quartic T v _ ε c2 c1 c0 hr hTwo ht hv

def connect(A:E)(q:K)(w:W):Pair K W→ₗ[K]Pair K W where
  toFun x:=(0,(q*x.1) • w+(2*q) • A x.2)
  map_add' x y:=by
    apply Prod.ext <;> simp [map_add,mul_add,add_smul,smul_add] <;> module
  map_smul' c x:=by
    apply Prod.ext <;> simp [map_smul,smul_eq_mul,smul_smul,smul_add] <;> module

def pairBlocks(A T:E)(q:K)(v w:W):Module.End K (Pair K W×Pair K W×Pair K W):=
  upper (pairBlock T v q 0)
    (upper (pairBlock T v q 1) (pairBlock T v q 2) (connect A q w))
    ((connect A 1 w).comp (LinearMap.fst K (Pair K W) (Pair K W)))

def regroupPair:H K W→ₗ[K](Pair K W×Pair K W×Pair K W) where
  toFun z:=((z.1,z.2.2.2.1),(z.2.1,z.2.2.2.2.1),(z.2.2.1,z.2.2.2.2.2))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem regroupPair_injective:Function.Injective (regroupPair (K:=K) (W:=W)):=by
  intro x y h
  rcases x with ⟨a,b,c,d,e,f⟩
  rcases y with ⟨a',b',c',d',e',f'⟩
  simp only [regroupPair,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  rfl

theorem regroupPair_intertwine(A T:E)(q:K)(v w:W)(z:H K W):
    regroupPair (action A ((2:K) • T) q v w z)=
      pairBlocks A T q v w (regroupPair z):=by
  ext <;> simp [regroupPair,action,raw,pairBlocks,pairBlock,pairOp,upper,lower,
    scalarEnd,scalarFeed,connect,LinearMap.smul_apply,smul_add,smul_smul,smul_eq_mul]
    <;> first | (ring; done) | module

#print axioms pair_ann
#print axioms quartic_factor
#print axioms pairBlock_ann
#print axioms regroupPair_intertwine
end RankFiveQ1IdempotentPairAnnihilator
