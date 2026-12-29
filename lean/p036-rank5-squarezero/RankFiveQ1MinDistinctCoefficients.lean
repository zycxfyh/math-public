import RankFiveQ1DistinctTail
import RankFiveQ1MinDistinctGate

noncomputable section
namespace RankFiveQ1MinDistinctCoefficients
open RankFiveAffineRelation RankFiveQ1RestrictedCoefficients RankFiveQ1SpectralSquare
open RankFiveQ1FullCoefficient RankFiveQ1FullBlocks RankFiveQ1GeneralizedProjection
open RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem all_source_coefficients [Infinite K][FiniteDimensional K W]
    (d:Data K W)(r s q2 q1 q0:K)(ha:d.a=1)(hd:d.d0=0)
    (hc:CubicRelation d q2 q1 q0)(hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s):
    ∀i:Fin 6,tailCoeffs d (-(r+s)) (r*s) i=0:=by
  have hnon:d.a≠0:=by rw [ha];exact one_ne_zero
  have h(t:K):∑i,t^i.val • tailCoeffs d (-(r+s)) (r*s) i=0:=by
    rw [tail_expand,←normalized_tail d ha hd t,←hp,←hq]
    exact quad_tail_zero d q2 q1 q0 hnon hc t 0
  intro i
  exact coefficients_zero _ h i

theorem linear_operator [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(ha:Affine A B 1 ε (-(r+s)) (r*s))
    (hA:∀x,quad B (-(r+s)) (r*s) (A x)=0):
    ∀x,crossLinear A B (-(r+s)) (A x+cross B ε x)=0:=by
  intro x
  have h:fullCoeffs A B ε (-(r+s)) (r*s) x 1=0:=
    coefficients_zero _ (fun t=>by rw [full_expand A B ε (-(r+s)) (r*s) t,ha]) 1
  have hLA:quad B (-(r+s)) (r*s) (affineLinear A B x)=0:=by
    simp only [affineLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_add,map_sub,map_smul,quad_commutes,hA,map_zero,add_zero,sub_zero,smul_zero]
  change quad B (-(r+s)) (r*s) (affineLinear A B x)+crossLinear A B (-(r+s)) (affineConstant A B ε x)=0 at h
  rw [hLA,zero_add] at h
  exact h

#print axioms all_source_coefficients
#print axioms linear_operator
end RankFiveQ1MinDistinctCoefficients