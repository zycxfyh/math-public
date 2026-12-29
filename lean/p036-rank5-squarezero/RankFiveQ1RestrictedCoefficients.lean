import RankFiveQ1SpectralSquare
import RankFiveQ1DoubleCoefficients

noncomputable section
namespace RankFiveQ1RestrictedCoefficients
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1SpectralSquare
open scoped BigOperators
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

def crossLinear (A B:Module.End K W)(p:K):Module.End K W:=B*A+A*B+p • A
def affineConstant (A B:Module.End K W)(ε:K):Module.End K W:=A+cross B ε
def affineLinear (A B:Module.End K W):Module.End K W:=
  (2:K) • (B*A+A*B-A)

def affineCoeffs (A B:Module.End K W)(ε p:K)(x:W):Fin 5→W :=
  ![0,
    crossLinear A B p (affineConstant A B ε x),
    crossLinear A B p (affineLinear A B x)+A (A (affineConstant A B ε x)),
    (2:K) • crossLinear A B p (A (A x))+A (A (affineLinear A B x)),
    (2:K) • A (A (A (A x)))]

theorem affine_expand (A B:Module.End K W)(ε p q t:K)
    (hP:∀x,quad B p q x=0)(x:W):
    ∑i,t^i.val • affineCoeffs A B ε p x i=
      quad (B+t • A) p q ((1+(2*ε-1)*t) • A x+cross (B+t • A) ε x) := by
  have hp(y:W):B (B y)+p • B y+q • y=0:=by simpa only [quad_apply] using hP y
  have hquad(y:W):quad (B+t • A) p q y=
      t • crossLinear A B p y+t^2 • A (A y):=by
    calc
      _=quad B p q y+t • crossLinear A B p y+t^2 • A (A y):=by
        simp [quad_apply,crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
          map_add,map_smul,smul_add,smul_smul] <;> module
      _=_:=by rw [hP,zero_add]
  have hL:(1+(2*ε-1)*t) • A x+cross (B+t • A) ε x=
      affineConstant A B ε x+t • affineLinear A B x+t^2 • ((2:K) • A (A x)):=by
    simp [affineConstant,affineLinear,cross_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module
  rw [hquad,hL]
  simp [affineCoeffs,Fin.sum_univ_succ,map_add,map_smul,smul_add,smul_smul] <;> module

theorem restricted_coefficients [Infinite K] [FiniteDimensional K W]
    (A B:Module.End K W)(ε p q:K)
    (hP:∀x,quad B p q x=0)(hA:Affine A B 1 ε p q):
    let C:=crossLinear A B p
    let L0:=affineConstant A B ε
    let L1:=affineLinear A B
    C*L0=0 ∧ C*L1+A*A*L0=0 ∧ (2:K) • (C*A*A)+A*A*L1=0 := by
  dsimp
  have h(x:W)(i:Fin 5):affineCoeffs A B ε p x i=0:=
    coefficients_zero _ (fun t=>by rw [affine_expand A B ε p q t hP,hA]) i
  refine ⟨?_,?_,?_⟩
  · ext x
    simpa [affineCoeffs,Module.End.mul_apply] using h x 1
  · ext x
    simpa [affineCoeffs,Module.End.mul_apply,LinearMap.add_apply] using h x 2
  · ext x
    simpa [affineCoeffs,Module.End.mul_apply,LinearMap.smul_apply,LinearMap.add_apply] using h x 3

/-- In repeated-root case P(B)=(B-bI)²=0, actual coefficients
become the exact already kernel-verified repeated-root ring premises. -/
theorem repeated_forms (A B:Module.End K W)(ε b:K)
    (hP:∀x,quad B (-(2*b)) (b*b) x=0):
    let N:=B-b • 1
    let C:=N*A+A*N
    let δ:K:=(b-ε)*(2*b-1)
    let s:K:=4*b-2*ε-1
    let d:K:=4*b-2
    N*N=0 ∧ crossLinear A B (-(2*b))=C ∧
      affineConstant A B ε=A+δ • 1+s • N ∧ affineLinear A B=(2:K) • C+d • A := by
  dsimp
  have hNN:(B-b • 1)*(B-b • 1)=0:=by
    ext x
    have hh:=hP x
    simp only [quad_apply] at hh
    simp [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      Module.End.one_apply,map_sub,map_smul,smul_sub,smul_smul] <;>
      linear_combination (norm:=module) hh
  refine ⟨hNN,?_,?_,?_⟩
  · ext x
    simp [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,map_add,map_sub,map_smul,smul_smul] <;> module
  · ext x
    have hh:=hP x
    simp only [quad_apply] at hh
    simp [affineConstant,cross_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_sub,
      map_smul,smul_sub,smul_smul] <;>
      linear_combination (norm:=module) (2:K) • hh
  · ext x
    simp [affineLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,map_add,map_sub,map_smul,smul_smul] <;> module

#print axioms affine_expand
#print axioms restricted_coefficients
#print axioms repeated_forms
end RankFiveQ1RestrictedCoefficients
