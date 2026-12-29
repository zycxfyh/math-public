import RankFiveQ1RestrictedCoefficients
import RankFiveQ1RepeatedGlue

noncomputable section
namespace RankFiveQ1FullCoefficient
open RankFiveAffineRelation RankFiveQ1RestrictedCoefficients RankFiveQ1SpectralSquare
open RankFiveQ1RepeatedGlue
open scoped BigOperators
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Higher coefficients of the same actual affine identity without
restricting to ker P(B). Constant P(B) contributes only to x^0,x^1,x^2;
the cubic coefficient is unchanged. -/
def fullCoeffs (A B:E)(ε p q:K)(x:W):Fin 5→W :=
  ![quad B p q (affineConstant A B ε x),
    quad B p q (affineLinear A B x)+crossLinear A B p (affineConstant A B ε x),
    (2:K) • quad B p q (A (A x))+crossLinear A B p (affineLinear A B x)+A (A (affineConstant A B ε x)),
    (2:K) • crossLinear A B p (A (A x))+A (A (affineLinear A B x)),
    (2:K) • A (A (A (A x)))]

theorem full_expand (A B:E)(ε p q t:K)(x:W):
    ∑i,t^i.val • fullCoeffs A B ε p q x i=
      quad (B+t • A) p q ((1+(2*ε-1)*t) • A x+cross (B+t • A) ε x) := by
  have hquad(y:W):quad (B+t • A) p q y=
    quad B p q y+t • crossLinear A B p y+t^2 • A (A y):=by
    simp [quad_apply,crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,smul_add,smul_smul] <;> module
  have hL:(1+(2*ε-1)*t) • A x+cross (B+t • A) ε x=
      affineConstant A B ε x+t • affineLinear A B x+t^2 • ((2:K) • A (A x)):=by
    simp [affineConstant,affineLinear,cross_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
  rw [hquad,hL]
  simp [fullCoeffs,Fin.sum_univ_succ,map_add,map_smul,smul_add,smul_smul] <;> module

theorem cubic_coefficient [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hTwo:(2:K)≠0)(ha:Affine A B 1 ε (-(r+s)) (r*s)):
    let C:=crossLinear A B (-(r+s))
    C*A*A+A*A*C+(r+s-1) • (A*A*A)=0 := by
  let C:=crossLinear A B (-(r+s))
  change C*A*A+A*A*C+(r+s-1) • (A*A*A)=0
  have h(x:W):fullCoeffs A B ε (-(r+s)) (r*s) x 3=0:=
    coefficients_zero _ (fun t=>by rw [full_expand A B ε (-(r+s)) (r*s) t,ha]) 3
  ext x
  have hh:=h x
  change (2:K) • C (A (A x))+A (A (affineLinear A B x))=0 at hh
  have hL:affineLinear A B=(2:K) • C+(2*(r+s-1)) • A:=by
    ext z
    simp [affineLinear,C,crossLinear,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_add,smul_smul] <;> module
  rw [hL] at hh
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at hh
  change C (A (A x))+A (A (C x))+(r+s-1) • A (A (A x))=0
  apply (smul_eq_zero.mp (show (2:K) • (C (A (A x))+A (A (C x))+
    (r+s-1) • A (A (A x)))=0 from by linear_combination (norm:=module) hh)).resolve_left hTwo

#print axioms full_expand
#print axioms cubic_coefficient
end RankFiveQ1FullCoefficient
