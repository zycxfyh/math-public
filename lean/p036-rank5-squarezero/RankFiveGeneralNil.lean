import RankFiveSuttlesBridge
import RankFiveRankOneCore

namespace RankFiveGeneralNil
open RankFiveGeneralBlock RankFiveAmbientRank RankFiveSuttlesBridge
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

def xzero (u:U) (w:W) : Space K U W := (0,u,w)

theorem xzero_fifth (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (u:U) (w:W) :
    pp m (xzero u w) 4 =
      (0,0,d.A u (d.A u (d.A u (d.μ u u)))+
        (2:K) • d.A u (d.A u (d.A u (d.A u w)))) := by
  simp only [pp,h]
  ext
  · simp [formula,xzero]
  · simp [formula,xzero]
  · simp [formula,xzero,map_add,map_smul] <;> module

theorem four_zero (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hr:RankAtMostFive m weight)
    (hTwo:(2:K)≠0) : ∀u,d.A u ^ 4=0 := by
  have hp:=rank_pad m weight hr
  intro u
  ext w
  have h1:=fifth_zero m weight hp (x:=xzero u w) (by rfl)
  have h0:=fifth_zero m weight hp (x:=xzero u 0) (by rfl)
  rw [xzero_fifth m d h] at h1 h0
  have hh1:=congrArg (fun x:Space K U W=>x.2.2) h1
  have hh0:=congrArg (fun x:Space K U W=>x.2.2) h0
  simp at hh0
  simp [hh0] at hh1
  simpa [pow_succ,Module.End.mul_apply] using hh1.resolve_left hTwo

/-- The affine column terms vanish on any joint-kernel vector, precisely
the input required by the rank-one quartic theorem. -/
theorem joint_kernel_F (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (h:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (z:W) (hz:∀u,A u z=0) :
    ∀(u:U) (t:K),RankFiveRankOneCore.F (B+t • A u) q2 q1 q0 z=0 := by
  intro u t
  have hh:=congrArg (fun T:Module.End K W=>T z) (h (t • u))
  simpa [deltaOp,map_smul,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,hz,RankFiveRankOneCore.F] using hh

#print axioms xzero_fifth
#print axioms four_zero
#print axioms joint_kernel_F
end RankFiveGeneralNil
