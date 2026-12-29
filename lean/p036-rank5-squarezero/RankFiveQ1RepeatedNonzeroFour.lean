import RankFiveQ1RepeatedGlue
import RankFiveQ1QuotientSquare
import RankFiveQ1FullCoefficient

noncomputable section
namespace RankFiveQ1RepeatedNonzeroFour
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1QuotientSquare
open RankFiveQ1FullCoefficient RankFiveQ1RestrictedCoefficients RankFiveQ1RepeatedGlue
open RankFiveQ1DoubleNonzero RankFiveQ1DoubleWord RankFiveQ1ShiftWords RankFiveFullFlag
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Quadratic-image vectors in a double root are generalized eigenvectors
of order two. Nonzero cross scalar makes the fourth cross-power
annihilation possible only on zero. -/
theorem no_generalized_image (B:E)(ε b:K)(hδ:(b-ε)*(2*b-1)≠0)(y:W)
    (hp:quad B (-(2*b)) (b*b) y=0)
    (hn:let C:=cross B ε;C (C (C (C y)))=0):y=0:=by
  let u:=B y-b • y
  let C:=cross B ε
  have hu:B u=b • u:=by
    apply sub_eq_zero.mp
    rw [←quad_factored B b b y]
    simpa only [two_mul] using hp
  have hcu:C u=0:=cross_nil_eigen B ε b u hu (cross_four_on_shift B ε b y hn)
  rw [show C u=((b-ε)*(2*b-1)) • u from cross_eigen B ε b u hu] at hcu
  have hu0:u=0:=(smul_eq_zero.mp hcu).resolve_left hδ
  have hy:B y=b • y:=sub_eq_zero.mp hu0
  have hcy:C y=0:=cross_nil_eigen B ε b y hy hn
  rw [show C y=((b-ε)*(2*b-1)) • y from cross_eigen B ε b y hy] at hcy
  exact (smul_eq_zero.mp hcy).resolve_left hδ

theorem full_quad_zero (A B:E)(ε b:K)(hδ:(b-ε)*(2*b-1)≠0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A)
    (hP2:∀x,quad B (-(2*b)) (b*b) (quad B (-(2*b)) (b*b) x)=0):
    ∀x,quad B (-(2*b)) (b*b) x=0 := by
  let p:=-(2*b)
  let q:=b*b
  have hPA(x:W):quad B p q (A x)=-cross B ε (quad B p q x):=by
    have hh:=ha 0 x
    simp only [zero_smul,mul_zero,add_zero,one_smul,map_add,quad_cross_commutes] at hh
    exact eq_neg_of_add_eq_zero_left hh
  intro x
  exact no_generalized_image B ε b hδ _ (hP2 x) (projected_cross_four A B ε p q hPA hA x)

/-- Nonzero scalar double-root branch: no generalized image survives;
actual two coefficient relations and old common flag annihilate
(C=NA+AN) and then (A²), not merely four A's. -/
theorem nonzero_two_words [Infinite K] [IsAlgClosed K] [FiniteDimensional K W]
    (A B:E)(ε b:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hδ:(b-ε)*(2*b-1)≠0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A)
    (hP2:∀x,quad B (-(2*b)) (b*b) (quad B (-(2*b)) (b*b) x)=0)
    (l:List Bool)(hl:2≤l.count true):word A B l=0 := by
  let N:=B-b • (1:E)
  let C:=N*A+A*N
  let δ:K:=(b-ε)*(2*b-1)
  let s:K:=4*b-2*ε-1
  have hB:B=b • (1:E)+N:=by dsimp [N]; abel
  have hP:=full_quad_zero A B ε b hδ ha hA hP2
  obtain ⟨hNN,hC,hL,hL1⟩:=repeated_forms A B ε b hP
  change N*N=0 at hNN
  change crossLinear A B (-(2*b))=C at hC
  change affineConstant A B ε=A+δ • 1+s • N at hL
  obtain ⟨h0,h1,_⟩:=restricted_coefficients A B ε (-(2*b)) (b*b) hP ha
  change crossLinear A B (-(2*b))*affineConstant A B ε=0 at h0
  change crossLinear A B (-(2*b))*affineLinear A B+A*A*affineConstant A B ε=0 at h1
  rw [hC,hL] at h0
  rw [hC,hL] at h1
  have hflag:=full_flag A B 1 ε (-(2*b)) (b*b) one_ne_zero hTwo hThree hA ha
  have hnx(x:W):N (N x)=0:=congrArg (fun T:E=>T x) hNN
  have hcl(x:W):C (A x+δ • x+s • N x)=0:=by
    have hh:=congrArg (fun T:E=>T x) h0
    change (C*(A+δ • 1+s • N)) x=0 at hh
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] using hh
  have hz:C=0:=nonzero_constant A B b δ s hδ hflag hnx C hcl
  have hNA:N*A=-(A*N):=eq_neg_of_add_eq_zero_left hz
  rw [hz,zero_mul,zero_add] at h1
  have hcl2(x:W):(A*A) (A x+δ • x+s • N x)=0:=by
    have hh:=congrArg (fun T:E=>T x) h1
    change ((A*A)*(A+δ • 1+s • N)) x=0 at hh
    simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] using hh
  have hz2:A*A=0:=nonzero_constant A B b δ s hδ hflag hnx (A*A) hcl2
  apply shifted_word_zero A N B b hB 2 _ l hl
  intro u hu
  obtain ⟨T,hT⟩:=anticommute_word_left A N hNA u
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hu
  rw [hT,hm,pow_add,pow_two,hz2,zero_mul,zero_mul]

#print axioms no_generalized_image
#print axioms full_quad_zero
#print axioms nonzero_two_words
end RankFiveQ1RepeatedNonzeroFour
