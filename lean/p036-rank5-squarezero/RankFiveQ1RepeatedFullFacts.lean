import RankFiveQ1RepeatedNonzeroFour
import RankFiveQ1DistinctDegree

noncomputable section
namespace RankFiveQ1RepeatedFullFacts
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1FullCoefficient RankFiveQ1SpectralSquare
open RankFiveBlockModel RankFiveRelationBridge
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- These are the full un-restricted shift identities, including the
quadratic nilpotent term omitted only when working in ker P(B). -/
theorem full_forms (A B:E)(ε b:K):
    let N:=B-b • (1:E)
    let C:=N*A+A*N
    let δ:K:=(b-ε)*(2*b-1)
    let s:K:=4*b-2*ε-1
    let d:K:=4*b-2
    quad B (-(2*b)) (b*b)=N*N ∧
    crossLinear A B (-(2*b))=C ∧
    affineConstant A B ε=A+δ • 1+s • N+(2:K) • (N*N) ∧
    affineLinear A B=(2:K) • C+d • A := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    simp [quad_apply,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,Module.End.one_apply,map_sub,map_smul,smul_sub,smul_smul] <;> module
  · ext x
    simp [crossLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,Module.End.one_apply,map_sub,map_smul,smul_sub,smul_smul] <;> module
  · ext x
    simp [affineConstant,cross_apply,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,LinearMap.sub_apply,Module.End.one_apply,map_sub,map_smul,
      smul_add,smul_sub,smul_smul,←Nat.cast_smul_eq_nsmul K] <;> module
  · ext x
    simp [affineLinear,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.sub_apply,Module.End.one_apply,map_sub,map_smul,smul_add,smul_sub,smul_smul] <;> module

/-- Actual coefficient obligations in the full space, not on an
abstract guessed nilpotent word system. -/
structure Relations (A N:E)(s d:K):Prop where
  N4:N*N*N*N=0
  A4:A*A*A*A=0
  R2:N*N*(A+s • N+(2:K) • (N*N))=0
  R3:N*N*((2:K) • (N*A+A*N)+d • A)+(N*A+A*N)*(A+s • N+(2:K) • (N*N))=0
  R4:(2:K) • (N*N*A*A)+(N*A+A*N)*((2:K) • (N*A+A*N)+d • A)+
      A*A*(A+s • N+(2:K) • (N*N))=0
  R5:(2:K) • ((N*A+A*N)*A*A)+A*A*((2:K) • (N*A+A*N)+d • A)=0

theorem full_relations [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε b:K)(hδ:(b-ε)*(2*b-1)=0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A)
    (hP2:∀x,quad B (-(2*b)) (b*b) (quad B (-(2*b)) (b*b) x)=0):
    Relations A (B-b • 1) (4*b-2*ε-1) (4*b-2) := by
  let N:=B-b • (1:E)
  let p:=-(2*b)
  let q:=b*b
  let s:=4*b-2*ε-1
  let d:=4*b-2
  obtain ⟨hQ,hC,hL,hL1⟩:=full_forms A B ε b
  change quad B p q=N*N at hQ
  change crossLinear A B p=N*A+A*N at hC
  change affineConstant A B ε=A+((b-ε)*(2*b-1)) • 1+s • N+(2:K) • (N*N) at hL
  change affineLinear A B=(2:K) • (N*A+A*N)+d • A at hL1
  rw [hδ,zero_smul,add_zero] at hL
  have h(x:W)(i:Fin 5):fullCoeffs A B ε p q x i=0:=
    coefficients_zero _ (fun t=>by rw [full_expand A B ε p q t,ha]) i
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext x
    have hh:=hP2 x
    rw [hQ] at hh
    simpa only [Module.End.mul_apply,LinearMap.zero_apply] using hh
  · ext x; simpa only [Module.End.mul_apply,LinearMap.zero_apply] using hA x
  · ext x
    have hr:=h x 0
    change quad B p q (affineConstant A B ε x)=0 at hr
    rw [hQ,hL] at hr
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply] using hr
  · ext x
    have hr:=h x 1
    change quad B p q (affineLinear A B x)+crossLinear A B p (affineConstant A B ε x)=0 at hr
    rw [hQ,hC,hL,hL1] at hr
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply] using hr
  · ext x
    have hr:=h x 2
    change (2:K) • quad B p q (A (A x))+crossLinear A B p (affineLinear A B x)+A (A (affineConstant A B ε x))=0 at hr
    rw [hQ,hC,hL,hL1] at hr
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply] using hr
  · ext x
    have hr:=h x 3
    change (2:K) • crossLinear A B p (A (A x))+A (A (affineLinear A B x))=0 at hr
    rw [hC,hL1] at hr
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply] using hr

/-- Full normalized tail coefficients with the genuine vector seeds.
This form is used for the exact small integer certificate identities. -/
def seedY (A N:E)(k l:K)(v w:W):Fin 4→W:=
  ![v,k • v+(2:K) • N v+w,(2:K) • A v+l • w+N w,A w]

def seedRows (A N:E)(k l:K)(v w:W):Fin 6→W:=
  let C:=N*A+A*N
  let y:=seedY A N k l v w
  ![N (N (y 0)),N (N (y 1))+C (y 0),
    N (N (y 2))+C (y 1)+A (A (y 0)),
    N (N (y 3))+C (y 2)+A (A (y 1)),
    C (y 3)+A (A (y 2)),A (A (y 3))]

theorem source_rows [Infinite K] [FiniteDimensional K W]
    (d:Data K W)(b q2 q1 q0:K)(ha:d.a=1)(hd:d.d0=0)
    (hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(2*b))(hq:q1+d.ε*(q2+d.ε)=b*b):
    ∀i:Fin 6,seedRows d.A (d.B-b • 1) (2*b-1) (b+d.ε-1) d.v d.w0 i=0 := by
  let N:=d.B-b • (1:E)
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have h(t:K):∑i,t^i.val • tailCoeffs d (-(2*b)) (b*b) i=0:=by
    rw [tail_expand,←normalized_tail d ha hd t,←hp,←hq]
    exact quad_tail_zero d q2 q1 q0 hnon hc t 0
  obtain ⟨hQ,hC,_,_⟩:=full_forms d.A d.B d.ε b
  have h1:seedY d.A N (2*b-1) (b+d.ε-1) d.v d.w0 1=y1 d:=by
    simp [seedY,y1,N,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,smul_sub,smul_smul] <;> module
  have h2:seedY d.A N (2*b-1) (b+d.ε-1) d.v d.w0 2=y2 d:=by
    simp [seedY,y2,N,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,smul_sub,smul_smul] <;> module
  have hy:seedY d.A N (2*b-1) (b+d.ε-1) d.v d.w0=![d.v,y1 d,y2 d,y3 d]:=by
    funext i
    fin_cases i
    · rfl
    · exact h1
    · exact h2
    · rfl
  have hm:mixed d (-(2*b))=N*d.A+d.A*N:=hC
  change quad d.B (-(2*b)) (b*b)=N*N at hQ
  intro i
  have hh:=coefficients_zero _ h i
  have he:seedRows d.A N (2*b-1) (b+d.ε-1) d.v d.w0 i=tailCoeffs d (-(2*b)) (b*b) i:=by
    simp only [seedRows,hy,tailCoeffs,hQ,hm,Module.End.mul_apply]
    rfl
  exact he.trans hh

#print axioms full_forms
#print axioms full_relations
#print axioms source_rows
end RankFiveQ1RepeatedFullFacts
