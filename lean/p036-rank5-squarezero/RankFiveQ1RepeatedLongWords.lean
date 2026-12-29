import RankFiveQ1RepeatedFullFacts

noncomputable section
namespace RankFiveQ1RepeatedLongWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1FullCoefficient RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord
open RankFiveQ1RepeatedGlue RankFiveQ1SixWords
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Raw shift N and A each send the quadratic projection into
the image of N; either second letter makes that projection zero. -/
theorem two_raw_into_kernel (A B:E)(ε b:K)(hδ:(b-ε)*(2*b-1)=0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))
    (hP2:∀x,quad B (-(2*b)) (b*b) (quad B (-(2*b)) (b*b) x)=0):
    let N:=B-b • (1:E)
    ∀i j:Bool,∀x:W,quad B (-(2*b)) (b*b)
      ((if i then A else N) ((if j then A else N) x))=0 := by
  let N:=B-b • (1:E)
  let P:=quad B (-(2*b)) (b*b)
  let s:=4*b-2*ε-1
  obtain ⟨hQ,_,hL,_⟩:=full_forms (0:E) B ε b
  change P=N*N at hQ
  change affineConstant 0 B ε=0+((b-ε)*(2*b-1)) • 1+s • N+(2:K) • (N*N) at hL
  have hcross:cross B ε=s • N+(2:K) • P:=by
    rw [hδ,zero_smul,zero_add,zero_add,←hQ] at hL
    simpa [affineConstant] using hL
  have hPP(x:W):P (P x)=0:=hP2 x
  have hPA(x:W):P (A x)= -s • N (P x):=by
    have hh:=ha 0 x
    simp only [zero_smul,mul_zero,add_zero,one_smul,map_add,quad_cross_commutes] at hh
    have h:P (A x)=-cross B ε (P x):=eq_neg_of_add_eq_zero_left hh
    rw [h,hcross,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,hPP,smul_zero,add_zero,←neg_smul]
  have hPN(x:W):P (N x)=N (P x):=by
    change P (B x-b • x)=B (P x)-b • P x
    rw [map_sub,map_smul,quad_commutes]
  have hNN(x:W):N (N (P x))=0:=by
    have h:=hPP x
    rw [hQ] at h
    change (N*N) (P x)=0; rw [hQ]; exact h
  change ∀i j:Bool,∀x:W,P ((if i then A else N) ((if j then A else N) x))=0
  intro i j x
  cases i <;> cases j
  · change P (N (N x))=0
    rw [hPN,hPN,hNN]
  · change P (N (A x))=0
    rw [hPN,hPA,map_smul,hNN,smul_zero]
  · change P (A (N x))=0
    rw [hPA,hPN,hNN,smul_zero]
  · change P (A (A x))=0
    rw [hPA,hPA,map_smul,hNN,smul_zero,smul_zero]

theorem restricted_five [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε b:K)(hTwo:(2:K)≠0)(hδ:(b-ε)*(2*b-1)=0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A):
    let S:=LinearMap.ker (quad B (-(2*b)) (b*b))
    let hS:Stable A B S:=by simpa [S] using kernel_stable A B 1 ε (-(2*b)) (b*b) 0 (by simp) ha
    let As:=A.restrict hS.1
    let Bs:=B.restrict hS.2
    FiveWords As (Bs-b • 1) := by
  let S:=LinearMap.ker (quad B (-(2*b)) (b*b))
  have hS:Stable A B S:=by simpa [S] using kernel_stable A B 1 ε (-(2*b)) (b*b) 0 (by simp) ha
  let As:=A.restrict hS.1
  let Bs:=B.restrict hS.2
  let N:=Bs-b • 1
  let C:=N*As+As*N
  let s:=4*b-2*ε-1
  let d:=4*b-2
  have hsP(x:S):quad Bs (-(2*b)) (b*b) x=0:=by
    apply Subtype.val_injective
    change (quad Bs (-(2*b)) (b*b) x).1=0
    have hz:quad B (-(2*b)) (b*b) x.1=0:=x.2
    rw [quad_apply] at hz
    simpa [quad_apply,Bs,LinearMap.restrict_apply] using hz
  have hsa:Affine As Bs 1 ε (-(2*b)) (b*b):=restrict_affine A B S hS 1 ε (-(2*b)) (b*b) ha
  have hsA:FourZero As:=restrict_four_zero A B S hS hA
  obtain ⟨hNN,hC,hL,hL1⟩:=repeated_forms As Bs ε b hsP
  change N*N=0 at hNN
  change crossLinear As Bs (-(2*b))=C at hC
  change affineConstant As Bs ε=As+((b-ε)*(2*b-1)) • 1+s • N at hL
  change affineLinear As Bs=(2:K) • C+d • As at hL1
  obtain ⟨h0,h1,h2⟩:=restricted_coefficients As Bs ε (-(2*b)) (b*b) hsP hsa
  change crossLinear As Bs (-(2*b))*affineConstant As Bs ε=0 at h0
  change crossLinear As Bs (-(2*b))*affineLinear As Bs+As*As*affineConstant As Bs ε=0 at h1
  change (2:K) • (crossLinear As Bs (-(2*b))*As*As)+As*As*affineLinear As Bs=0 at h2
  rw [hδ,zero_smul,add_zero] at hL
  rw [hC,hL] at h0
  rw [hC,hL,hL1] at h1
  rw [hC,hL1] at h2
  have h4:As*As*As*As=0:=by apply LinearMap.ext; intro x; exact hsA x
  exact zero_scalar_words As N b ε hTwo h4 hNN hδ h0 h1 h2

/-- The bound seven is actual, not a presumption of a finite-word
certificate. Rightmost two raw letters reach ker P(B), then any five
of the same restricted operators annihilate by the earlier theorem. -/
theorem seven_raw_zero [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε b:K)(hTwo:(2:K)≠0)(hδ:(b-ε)*(2*b-1)=0)
    (ha:Affine A B 1 ε (-(2*b)) (b*b))(hA:FourZero A)
    (hP2:∀x,quad B (-(2*b)) (b*b) (quad B (-(2*b)) (b*b) x)=0)
    (l:List Bool)(hl:7≤l.length):word A (B-b • 1) l=0 := by
  let N:=B-b • (1:E)
  let S:=LinearMap.ker (quad B (-(2*b)) (b*b))
  have hS:Stable A B S:=by simpa [S] using kernel_stable A B 1 ε (-(2*b)) (b*b) 0 (by simp) ha
  have hSN:Stable A N S:=⟨hS.1,fun x h=>S.sub_mem (hS.2 x h) (S.smul_mem _ h)⟩
  let As:=A.restrict hS.1
  let Bs:=B.restrict hS.2
  have he:N.restrict hSN.2=Bs-b • 1:=by apply LinearMap.ext; intro x; apply Subtype.val_injective; rfl
  have hfive:FiveWords As (Bs-b • 1):=restricted_five A B ε b hTwo hδ ha hA
  let p:=l.take (l.length-2)
  let q:=l.drop (l.length-2)
  have hp:5≤p.length:=by simp [p]; omega
  have hq:q.length=2:=by simp [q]; omega
  have heq:l=p++q:=(List.take_append_drop _ _).symm
  have hqS(x:W):word A N q x∈S:=by
    rcases q with _|⟨i,q⟩
    · simp at hq
    rcases q with _|⟨j,q⟩
    · simp at hq
    rcases q with _|⟨k,q⟩
    · change quad B (-(2*b)) (b*b) (word A N [i,j] x)=0
      have h:=two_raw_into_kernel A B ε b hδ ha hP2 i j x
      cases i <;> cases j <;> simpa only [word,letter,Module.End.mul_apply,Module.End.one_apply,ite_true,ite_false,Bool.false_eq_true] using h
    · simp at hq
  ext x
  rw [heq,word_append]
  change word A N p (word A N q x)=0
  let y:S:=⟨word A N q x,hqS x⟩
  have hh:=word_to_restrict A N S hSN p y
  change (word As (N.restrict hSN.2) p y).1=word A N p y.1 at hh
  rw [he,long_zero As (Bs-b • 1) hfive p hp,LinearMap.zero_apply] at hh
  exact hh.symm

#print axioms two_raw_into_kernel
#print axioms restricted_five
#print axioms seven_raw_zero
end RankFiveQ1RepeatedLongWords
