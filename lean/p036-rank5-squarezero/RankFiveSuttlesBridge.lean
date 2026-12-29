import RankFiveGeneralBlock
import RankFiveCubicCoefficient
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace RankFiveSuttlesBridge
open RankFiveGeneralBlock RankFiveCubicCoefficient
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def deltaOp (E : Module.End K U) (a:U) (B:Module.End K W)
    (A : U →ₗ[K] Module.End K W) (q2 q1 q0:K) (u:U) : Module.End K W :=
  let T:=B+A u
  let α:=a+(2:K) • E u-u
  let Y₀:=A α
  let Y₁:=A (E α)
  let Y₂:=A (E (E α))
  Q T q2 q1 q0*((2:K) • T-1)+T*T*Y₀+T*Y₁+Y₂+
    q2 • (T*Y₀+Y₁)+q1 • Y₀

theorem delta_zero (d:Data K U W) (q2 q1 q0:K)
    (h:CubicRelation d q2 q1 q0) (u:U) :
    deltaOp d.E d.a d.B d.A q2 q1 q0 u=0 := by
  ext w
  have hh:=cubic_delta d q2 q1 q0 h u w
  simp only [deltaOp,Q,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
    LinearMap.zero_apply,D,α] at *
  exact hh

variable {W' : Type*} [AddCommGroup W'] [Module K W']

theorem delta_intertwine (E:Module.End K U) (a:U)
    (B:Module.End K W) (A:U →ₗ[K] Module.End K W)
    (B':Module.End K W') (A':U →ₗ[K] Module.End K W')
    (f:W →ₗ[K] W') (hb:∀z,f (B z)=B' (f z))
    (ha:∀v z,f (A v z)=A' v (f z))
    (q2 q1 q0:K) (u:U) (w:W) :
    f (deltaOp E a B A q2 q1 q0 u w)=deltaOp E a B' A' q2 q1 q0 u (f w) := by
  simp only [deltaOp,Q,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,
    map_add,map_sub,map_smul,hb,ha]

/-- This is the actual invariant-subquotient transfer. The intermediary
is an invariant submodule (injective i) and a surjective quotient p.
No extension of arbitrary endomorphisms to a quotient is assumed. -/
theorem delta_subquotient {W₀ : Type*} [AddCommGroup W₀] [Module K W₀]
    (E:Module.End K U) (a:U)
    (B:Module.End K W) (A:U →ₗ[K] Module.End K W)
    (B₀:Module.End K W₀) (A₀:U →ₗ[K] Module.End K W₀)
    (B':Module.End K W') (A':U →ₗ[K] Module.End K W')
    (i:W₀ →ₗ[K] W) (hi:Function.Injective i)
    (p:W₀ →ₗ[K] W') (hp:Function.Surjective p)
    (hib:∀z,i (B₀ z)=B (i z)) (hia:∀v z,i (A₀ v z)=A v (i z))
    (hpb:∀z,p (B₀ z)=B' (p z)) (hpa:∀v z,p (A₀ v z)=A' v (p z))
    (q2 q1 q0:K) (h:∀u,deltaOp E a B A q2 q1 q0 u=0) :
    ∀u,deltaOp E a B' A' q2 q1 q0 u=0 := by
  intro u
  ext x
  obtain ⟨z,rfl⟩:=hp x
  have hz : deltaOp E a B₀ A₀ q2 q1 q0 u z=0 := by
    apply hi
    rw [delta_intertwine E a B₀ A₀ B A i hib hia,h u]
    simp
  have hh:=delta_intertwine E a B₀ A₀ B' A' p hpb hpa q2 q1 q0 u z
  rw [hz,map_zero] at hh
  simpa using hh.symm

theorem delta_rescale (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K) (u:U) (t:K) :
    deltaOp E a B A q2 q1 q0 (t • u)=
      expr B (A u) (A a) (A (E a)) (A (E (E a)))
        ((2:K) • A (E u)-A u)
        ((2:K) • A (E (E u))-A (E u))
        ((2:K) • A (E (E (E u)))-A (E (E u))) q2 q1 q0 t := by
  have h0 : A (a+(2:K) • E (t • u)-t • u)=
      A a+t • ((2:K) • A (E u)-A u) := by
    simp only [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul]
    module
  have h1 : A (E (a+(2:K) • E (t • u)-t • u))=
      A (E a)+t • ((2:K) • A (E (E u))-A (E u)) := by
    simp only [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul]
    module
  have h2 : A (E (E (a+(2:K) • E (t • u)-t • u)))=
      A (E (E a))+t • ((2:K) • A (E (E (E u)))-A (E (E u))) := by
    simp only [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul]
    module
  simp only [map_smul] at h0 h1 h2
  simp only [deltaOp,expr,map_smul,h0,h1,h2]

theorem pencil_coefficient (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0)
    (h:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (hcube:∀u,A u*A u*A u=0) (u:U) :
    A u*A u*B*A u+A u*B*A u*A u+A u*A u*A (E u)=0 := by
  apply obstruction_zero B (A u) (A a) (A (E a)) (A (E (E a))) (A (E u))
    ((2:K) • A (E (E u))-A (E u))
    ((2:K) • A (E (E (E u)))-A (E (E u))) q2 q1 q0 hTwo hThree (hcube u)
  intro t
  rw [←delta_rescale E a B A q2 q1 q0 u t,h]

#print axioms delta_zero
#print axioms delta_intertwine
#print axioms delta_subquotient
#print axioms delta_rescale
#print axioms pencil_coefficient
end RankFiveSuttlesBridge
