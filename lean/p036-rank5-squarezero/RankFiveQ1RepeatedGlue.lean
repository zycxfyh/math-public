import RankFiveQ1DoubleNonzero
import RankFiveQ1ShiftWords

noncomputable section
namespace RankFiveQ1RepeatedGlue
open RankFiveQ1RestrictedCoefficients RankFiveQ1DoubleWord
open RankFiveQ1DoubleNonzero RankFiveQ1ShiftWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveFullFlag
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

def sc (b:K):E:=b • 1
theorem sc_commute (b:K)(T:E):Commute (sc b) T:=by
  show sc b*T=T*sc b
  ext x
  simp [sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,map_smul]
theorem sc_product (a b:K):(sc a:E)*sc b=sc (a*b):=by
  ext x
  simp [sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,smul_smul,mul_comm b a]
theorem sc_cancel (b:K)(hb:b≠0)(T:E)(h:(sc b:E)*T=0):T=0:=by
  ext x
  have hh:=congrArg (fun f:E=>f x) h
  have hz:b • T x=0:=by simpa [sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply] using hh
  exact (smul_eq_zero.mp hz).resolve_left hb
theorem sc_nonzero (b:K)(h:(sc b:E)≠0):b≠0:=by
  intro he
  exact h (by simp [sc,he])
theorem sc_two:(2:E)=sc (2:K):=by
  ext x
  simp [sc,Module.End.natCast_apply,←Nat.cast_smul_eq_nsmul K]
theorem sc_four:(4:E)=sc (4:K):=by
  ext x
  simp [sc,Module.End.natCast_apply,←Nat.cast_smul_eq_nsmul K]

/-- Actual repeated root with zero scalar coefficient. Connect the
native affine coefficient equalities to the previously checked ring
theorem (no unverified solver certificates). -/
theorem zero_scalar_words (A N:E)(b ε:K)
    (hTwo:(2:K)≠0)(hA4:A*A*A*A=0)(hNN:N*N=0)
    (hδ:(b-ε)*(2*b-1)=0)
    (h1:let C:=N*A+A*N;let s:K:=4*b-2*ε-1; C*(A+s • N)=0)
    (h2:let C:=N*A+A*N;let s:K:=4*b-2*ε-1;let d:K:=4*b-2
       C*((2:K) • C+d • A)+A*A*(A+s • N)=0)
    (h3:let C:=N*A+A*N;let d:K:=4*b-2
       (2:K) • (C*A*A)+A*A*((2:K) • C+d • A)=0) :
    FiveWords A N := by
  let C:E:=N*A+A*N
  let s:K:=4*b-2*ε-1
  let d:K:=4*b-2
  let S:E:=sc s
  let D:E:=sc d
  let H:E:=sc (1/2:K)
  have hca(x:W):C (A x)=-s • C (N x):=by
    have hh:=congrArg (fun T:E=>T x) h1
    have h':C (A x)+s • C (N x)=0:=by simpa [C,s,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,map_add,map_smul] using hh
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left h'
  have hCA:C*A=-(S*C*N):=by
    ext x
    simpa [S,sc,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,
      LinearMap.neg_apply,neg_smul] using hca x
  have hn(x:W):N (N x)=0:=by
    simpa [Module.End.mul_apply] using congrArg (fun T:E=>T x) hNN
  have hca2(x:W):C (A (A x))=-s • C (C x):=by
    have he:C (C x)=C (N (A x))+C (A (N x)):=by
      change C ((N*A+A*N) x)=_
      simp [Module.End.mul_apply,LinearMap.add_apply,map_add]
    have hz:C (A (N x))=0:=by rw [hca,hn,map_zero,smul_zero]
    rw [hz,add_zero] at he
    rw [hca,←he]
  have hIII:A*A*A+S*A*A*N-S*D*C*N+2*C*C=0:=by
    ext x
    have hh:=congrArg (fun T:E=>T x) h2
    change (C*((2:K) • C+d • A)+A*A*(A+s • N)) x=0 at hh
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at hh
    rw [hca] at hh
    rw [sc_two]
    simp [S,D,sc,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,smul_smul] <;>
      linear_combination (norm:=module) hh
  have hIV:2*A*A*C-2*S*C*C+D*A*A*A=0:=by
    ext x
    have hh:=congrArg (fun T:E=>T x) h3
    change ((2:K) • (C*A*A)+A*A*((2:K) • C+d • A)) x=0 at hh
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul] at hh
    rw [hca2] at hh
    rw [sc_two]
    simp [S,D,sc,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,smul_smul] <;>
      linear_combination (norm:=module) hh
  have hH:H*2=1:=by
    rw [sc_two,sc_product]
    have hh:(1/2:K)*2=1:=by field_simp [hTwo]
    rw [hh]; simp [sc]
  have hFour:(4:K)≠0:=by
    have he:(4:K)=2*2:=by ring
    rw [he]; exact mul_ne_zero hTwo hTwo
  apply reduced_from_coefficients A N C S D H hNN hA4 rfl hCA hIII hIV hH
    (sc_commute s A) (sc_commute s N) (sc_commute s C)
    (sc_commute d A) (sc_commute d N) (sc_commute d C)
    (sc_commute (1/2) A) (sc_commute (1/2) N) (sc_commute (1/2) C)
    (sc_commute (1/2) S) (sc_commute (1/2) D)
  · intro x hx; rw [sc_two] at hx; exact sc_cancel 2 hTwo x hx
  · intro x hx; rw [sc_four] at hx; exact sc_cancel 4 hFour x hx
  · intro hd x hx; exact sc_cancel d (sc_nonzero d hd) x hx
  · intro hd x hx
    change sc d*sc (1/2:K)*x=0 at hx
    rw [sc_product] at hx
    exact sc_cancel _ (mul_ne_zero (sc_nonzero d hd) (div_ne_zero one_ne_zero hTwo)) x hx
  · intro hd x hx
    have hd':d≠0:=sc_nonzero d hd
    have hb:2*b-1≠0:=by
      intro hh; apply hd'; dsimp [d]; linear_combination 2*hh
    have hbe:b=ε:=sub_eq_zero.mp ((mul_eq_zero.mp hδ).resolve_right hb)
    have hs:s≠0:=by
      dsimp [s]; rw [←hbe]
      intro hh; apply hb; linear_combination hh
    exact sc_cancel s hs x hx

/-- Actual repeated quadratic on a native restricted space:
regardless of scalar δ, every word with at least four A's is zero. -/
theorem repeated_four_words [Infinite K] [IsAlgClosed K] [FiniteDimensional K W]
    (A B:E)(ε b:K)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hP:∀x,quad B (-(2*b)) (b*b) x=0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A)
    (l:List Bool)(hl:4≤l.count true):word A B l=0:=by
  let N:=B-b • (1:E)
  let C:=N*A+A*N
  let δ:K:=(b-ε)*(2*b-1)
  let s:K:=4*b-2*ε-1
  let d:K:=4*b-2
  have hB:B=b • (1:E)+N:=by dsimp [N]; abel
  obtain ⟨hNN,hC,hL,hL1⟩:=repeated_forms A B ε b hP
  change N*N=0 at hNN
  change crossLinear A B (-(2*b))=C at hC
  change affineConstant A B ε=A+δ • 1+s • N at hL
  change affineLinear A B=(2:K) • C+d • A at hL1
  obtain ⟨h0,h1,h2⟩:=restricted_coefficients A B ε (-(2*b)) (b*b) hP ha
  change crossLinear A B (-(2*b))*affineConstant A B ε=0 at h0
  change crossLinear A B (-(2*b))*affineLinear A B+A*A*affineConstant A B ε=0 at h1
  change (2:K) • (crossLinear A B (-(2*b))*A*A)+A*A*affineLinear A B=0 at h2
  rw [hC,hL] at h0
  rw [hC,hL,hL1] at h1
  rw [hC,hL1] at h2
  have hA4:A*A*A*A=0:=by ext x; simpa [Module.End.mul_apply] using hA x
  apply shifted_word_zero A N B b hB 4 _ l hl
  by_cases hδ:δ=0
  · have h0':C*(A+s • N)=0:=by simpa [C,δ,s,hδ] using h0
    have h1':C*((2:K) • C+d • A)+A*A*(A+s • N)=0:=by simpa [C,δ,s,d,hδ] using h1
    have h2':(2:K) • (C*A*A)+A*A*((2:K) • C+d • A)=0:=by simpa [C,d] using h2
    exact four_A_zero A N (zero_scalar_words A N b ε hTwo hA4 hNN hδ h0' h1' h2')
  · have hflag:=full_flag A B 1 ε (-(2*b)) (b*b) one_ne_zero hTwo hThree hA ha
    have hnx(x:W):N (N x)=0:=by
      have hh:=congrArg (fun T:E=>T x) hNN
      change (N*N) x=0 at hh
      exact hh
    have hcl(x:W):C (A x+δ • x+s • N x)=0:=by
      have hh:=congrArg (fun T:E=>T x) h0
      change (C*(A+δ • 1+s • N)) x=0 at hh
      simpa only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply] using hh
    have hz:C=0:=nonzero_constant A B b δ s hδ hflag hnx C hcl
    have hNA:N*A=-(A*N):=eq_neg_of_add_eq_zero_left hz
    intro l hl
    exact anti_four_A A N hNA (by simpa [pow_succ] using hA4) l hl

#print axioms zero_scalar_words
#print axioms repeated_four_words
end RankFiveQ1RepeatedGlue
