import RankFiveSharpThreeLift
import RankFiveAmbientCoordinates
import Mathlib.Tactic.Module

noncomputable section
namespace RankFiveSharpThreeNormalize
open RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Replace the old quotient lift n with the actual generator defect
e²−e = a n+d0, a nonzero by monogenicity. -/
def normalize (d:Data K W) : Data K W where
  a:=1
  ε:=d.ε
  d0:=0
  v:=d.a • d.v+d.B d.d0-d.ε • d.d0
  w0:=d.a^2 • d.w0+(2*d.a) • d.A d.d0
  A:=d.a • d.A
  B:=d.B

def lift (d:Data K W) : (K×W)→ₗ[K](K×W) where
  toFun x:=(d.a*x.1,x.1 • d.d0+x.2)
  map_add' x y:=by ext <;> simp [mul_add,add_smul] <;> abel
  map_smul' c x:=by
    apply Prod.ext
    · change d.a*(c*x.1)=c*(d.a*x.1)
      ring
    · change (c*x.1) • d.d0+c • x.2=c • (x.1 • d.d0+x.2)
      rw [smul_add,smul_smul]

theorem lift_injective (d:Data K W) (ha:d.a≠0) : Function.Injective (lift d) := by
  intro x y hh
  have h1:d.a*x.1=d.a*y.1:=congrArg Prod.fst hh
  have he:x.1=y.1:=mul_left_cancel₀ ha h1
  have h2:x.1 • d.d0+x.2=y.1 • d.d0+y.2:=congrArg Prod.snd hh
  exact Prod.ext he (add_left_cancel (by simpa only [he] using h2))

theorem normalize_defect (d:Data K W) (β:K) (w:W) :
    lift d (defect (normalize d) β w)=defect d (d.a*β) (β • d.d0+w) := by
  ext
  · simp [lift,defect,alpha,normalize]; ring
  · simp [lift,defect,defectY,baseY,D,alpha,normalize,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_smul,smul_add,smul_sub] <;> module

theorem normalize_step (d:Data K W) (β:K) (w:W) (x:K×W) :
    lift d (stepL (normalize d) β w x)=stepL d (d.a*β) (β • d.d0+w) (lift d x) := by
  ext
  · simp [stepL_apply,lift,step,normalize]; ring
  · simp [stepL_apply,lift,step,col,D,normalize,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,smul_smul,smul_add,smul_sub] <;> module

theorem normalize_relation (d:Data K W) (ha:d.a≠0) (q2 q1 q0:K)
    (h:CubicRelation d q2 q1 q0) : CubicRelation (normalize d) q2 q1 q0 := by
  intro β w
  apply lift_injective d ha
  simp only [map_add,map_smul,map_zero,normalize_step,normalize_defect]
  exact h (d.a*β) (β • d.d0+w)

theorem normalized_square (d:Data K W)
    (hCube:∀w,d.A (d.A (d.A w))=0) :
    (normalize d).A ((normalize d).A (normalize d).w0) =
      d.a^4 • d.A (d.A d.w0) := by
  simp [normalize,LinearMap.smul_apply,map_add,map_smul,smul_smul,hCube] <;> module

theorem normalized_square_nonzero (d:Data K W) (ha:d.a≠0)
    (hCube:∀w,d.A (d.A (d.A w))=0) (hw:d.A (d.A d.w0)≠0) :
    (normalize d).A ((normalize d).A (normalize d).w0)≠0 := by
  rw [normalized_square d hCube]
  exact smul_ne_zero (pow_ne_zero _ ha) hw

#print axioms normalize_defect
#print axioms normalize_step
#print axioms normalize_relation
#print axioms normalized_square
end RankFiveSharpThreeNormalize
