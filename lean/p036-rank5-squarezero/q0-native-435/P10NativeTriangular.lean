import P10NativeFeature
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Prod
/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/
noncomputable section
namespace RankFiveQ1FeatureAnnihilator
open Polynomial RankFiveQ1FeatureLift RankFiveQ1DoubleWord
open scoped BigOperators
variable {K M N W:Type*} [Field K]
  [AddCommGroup M][Module K M][AddCommGroup N][Module K N]
  [AddCommGroup W][Module K W]

/-- Exact commuting square for polynomial evaluation on native endomorphisms. -/
theorem intertwine_pow (L:M→ₗ[K]N)(A:Module.End K M)(B:Module.End K N)
    (h:∀x,L (A x)=B (L x))(k:ℕ)(x:M):
    L ((A^k) x)=(B^k) (L x):=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [pow_succ',pow_succ',Module.End.mul_apply,
      Module.End.mul_apply,h,ih]

theorem intertwine_poly (L:M→ₗ[K]N)(A:Module.End K M)(B:Module.End K N)
    (h:∀x,L (A x)=B (L x))(p:K[X])(x:M):
    L (aeval A p x)=aeval B p (L x):=by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    intertwine_pow L A B h]

def lower(F:Module.End K M)(G:Module.End K N)(L:M→ₗ[K]N):
    Module.End K (M×N) where
  toFun x:=(F x.1,L x.1+G x.2)
  map_add':=by intro x y;ext <;> simp [map_add] <;> abel
  map_smul':=by intro c x;ext <;> simp [map_smul,smul_add]

def upper(F:Module.End K M)(G:Module.End K N)(L:N→ₗ[K]M):
    Module.End K (M×N) where
  toFun x:=(F x.1+L x.2,G x.2)
  map_add':=by intro x y;ext <;> simp [map_add] <;> abel
  map_smul':=by intro c x;ext <;> simp [map_smul,smul_add]

/-- Actual annihilator product for a two-block triangular operator.
No determinant expansion and no eigenbasis are needed. -/
theorem lower_ann(F:Module.End K M)(G:Module.End K N)(L:M→ₗ[K]N)
    (p q:K[X])(hp:aeval F p=0)(hq:aeval G q=0):
    aeval (lower F G L) (q*p)=0:=by
  let T:=lower F G L
  let π:=LinearMap.fst K M N
  let ι:=LinearMap.inr K M N
  have hπ(x:M×N):π (T x)=F (π x):=rfl
  have hι(x:N):ι (G x)=T (ι x):=by ext <;> simp [T,lower,ι,map_zero]
  apply LinearMap.ext
  intro z
  rw [map_mul,Module.End.mul_apply]
  let y:=aeval T p z
  have hy:π y=0:=by
    rw [show π y=aeval F p (π z) from intertwine_poly π T F hπ p z,hp,LinearMap.zero_apply]
  have hye:y=ι y.2:=by ext <;> first | exact hy | rfl
  change aeval T q y=0
  rw [hye,←intertwine_poly ι G T hι q y.2,hq,LinearMap.zero_apply,map_zero]

theorem upper_ann(F:Module.End K M)(G:Module.End K N)(L:N→ₗ[K]M)
    (p q:K[X])(hp:aeval F p=0)(hq:aeval G q=0):
    aeval (upper F G L) (p*q)=0:=by
  let T:=upper F G L
  let π:=LinearMap.snd K M N
  let ι:=LinearMap.inl K M N
  have hπ(x:M×N):π (T x)=G (π x):=rfl
  have hι(x:M):ι (F x)=T (ι x):=by ext <;> simp [T,upper,ι,map_zero]
  apply LinearMap.ext
  intro z
  rw [map_mul,Module.End.mul_apply]
  let y:=aeval T q z
  have hy:π y=0:=by
    rw [show π y=aeval G q (π z) from intertwine_poly π T G hπ q z,hq,LinearMap.zero_apply]
  have hye:y=ι y.1:=by ext <;> first | exact hy | rfl
  change aeval T p y=0
  rw [hye,←intertwine_poly ι F T hι p y.1,hp,LinearMap.zero_apply,map_zero]

def scalarEnd(c:K):Module.End K K:=c • 1

/-- Pointwise polynomial recurrence for the true coordinate iterates.
The separate constant weight-one component is killed by a factor X-1
in the ambient theorem; no confusion with the principal rank indexing. -/
theorem recurrence (A B C:Module.End K W)(q:K)(v w:W)
    (hc:∀i x,Nil A B i x→Nil A B i (C x))
    (hop:∀l:List Bool,3≤l.count true→word A B l=0)
    (hw:Nil A B 2 w)(p:K[X])(hp:aeval (action A C q v w) p=0)
    (u:K×W):
    ∑i∈Finset.range (p.natDegree+1),p.coeff i • iter A C q v w i u=0:=by
  have h:=congrArg (fun f:Module.End K (H K W)=>observe (f (feature u))) hp
  rw [aeval_eq_sum_range] at h
  simpa [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    ←projected_iter A B C q v w hc hop hw] using h

#print axioms intertwine_poly
#print axioms upper_ann
#print axioms recurrence
end RankFiveQ1FeatureAnnihilator
