import P10LargeRecurrence
import P10NativeGuardOriginal

/-! New characteristic-independent wrappers: use arbitrary five-point interpolation and exact prior algebraic proof declarations. Original accepted sources/objects remain unchanged. -/
noncomputable section
set_option maxHeartbeats 1500000

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W

theorem guards_from_actual_pencil_five(T A:Ew)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    BothGuards A T w:=by
  have hP:=actual_formal_P2_five T A v w ε p1 p0 hTwo hFive hd hA3 hOp hSource hGen
  have hF:=actual_formal_operator_five T A ε p1 p0 hTwo hFive hOp
  have split_case(r:K)(hr:pval p1 p0 r=0):BothGuards A T w:=by
    let s:= -p1-r
    have hTail:tail p1 p0=(X-C r)*(X-C s):=tail_factor p1 p0 r hr
    by_cases hrs:r=s
    · have hRep:tail p1 p0=(X-C r)^2:=by rw [hTail,←hrs,pow_two]
      exact repeated_guards_five T A v w ε r p1 p0 hRep hTwo hFive hd hA3 hP hF hSource hGen
    · exact distinct_guards_five T A v w ε p1 p0 r s hTail hrs hTwo hFive hd hA3 hP hF hOp hSource
  by_cases he:pval p1 p0 ε=0
  · exact split_case ε he
  by_cases hh:pval p1 p0 (1/2)=0
  · exact split_case (1/2) hh
  have hZero:=no_cross_P T A ε p1 p0 hTwo hd he hh hP hF
  obtain ⟨ho,hw⟩:=zero_P_gaps T A p1 p0 w hZero
  exact guards_of_gaps A T w ho hw
#print axioms guards_from_actual_pencil_five
end P10NativeGuardOriginal

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W
variable {m:Mul K V}{E N p:V}{S:Submodule K V}

theorem normalized_chart_guards_five(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hEq:E=p+N)(hp:ω p=1)(hpp:m p p=p)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(c:Chart m N p S):
    BothGuards c.A c.T c.w:=by
  have hq:=nonunit m ω E N S h p hp hpp c
  obtain ⟨c2,c1,c0,hCubic⟩:=actual_cubic ω E h hp hpp c
  have hr:=root_scalar c c2 c1 c0 hCubic hq
  have hd:2*c.ε-1≠0:=sub_ne_zero.mpr hq
  have hOp(u:K):opValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) u=0:=
    actual_operator c c2 c1 c0 hCubic hr u
  have hSource(u:K)(hu:u≠0):
      sourceValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) c.v c.w u=0:=
    actual_source c c2 c1 c0 hCubic hr u hu
  have hA3:=actual_A3_w ω E h c
  have hG:=actual_generated ω h hEq hp hpp c
  have hGen:Generated c.A c.T (trueSeedV c.T c.A c.v c.w c.ε) (trueSeedW c.A c.v c.w c.ε):=by
    simpa [P10NativeGuardGeneration.seedV,P10NativeGuardGeneration.seedW,trueSeedV,trueSeedW] using hG
  exact guards_from_actual_pencil_five c.T c.A c.v c.w c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε))
    hTwo hFive hd hA3 hOp hSource hGen
#print axioms normalized_chart_guards_five
end P10NativeGuardOriginal

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W
variable {m:Mul K V}{E N p:V}{S:Submodule K V}

theorem actual_chart_guards_five(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (c:Chart m N p S):BothGuards c.A c.T c.w:=by
  have hn:=normalize_lift m ω E N p S h hp hpp
  let N':=E-p
  have hEq:E=p+N':=by dsimp [N'];abel
  obtain ⟨c'⟩:=chart_exists m ω E N' S hn p hp
  have hh:=normalized_chart_guards_five ω hn hEq hp hpp hTwo hFive c'
  obtain ⟨a,z,hEz⟩:=point_exists ω E N S h.split p hp E h.split.weightE
  have hN':N'=a • N+z.1:=by dsimp [N'];rw [hEz];simp [point,injN] <;> abel
  have ha:a≠0:=by
    intro hz
    have he:N'=z.1:=by simpa [hz] using hN'
    apply hn.split.n_not
    change N' ∈ S
    rw [he]
    exact z.2
  have hA:c'.A=a • c.A:=by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (c'.A y).1=a • (c.A y).1
    rw [c'.actionA,c.actionA,hN']
    simp [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      h.Wsquare z.1 z.2 y.1 y.2]
  have hT:c'.T=c.T:=by
    apply LinearMap.ext
    intro y
    exact Subtype.ext (by rw [c'.actionT,c.actionT])
  have hw:c'.w=a^2 • c.w+(2*a) • c.A z:=by
    apply Subtype.ext
    change (c'.w).1=a^2 • c.w.1+(2*a) • (c.A z).1
    rw [←c'.nn,←c.nn,c.actionA,hN']
    simp [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,h.comm z.1 N,
      h.Wsquare z.1 z.2 z.1 z.2,pow_two,smul_add,smul_smul] <;> module
  rw [hA,hT,hw] at hh
  exact guards_descend_lift c.A c.T c.w z a ha hh
#print axioms actual_chart_guards_five
end P10NativeGuardOriginal

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W
variable {m:Mul K V}{E N p:V}{S:Submodule K V}

theorem original_generator_guards_five(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (c:Chart m N p S):
    BothGuards c.A (endOn m S E h.eStable) c.w:=by
  have hh:=actual_chart_guards_five ω h hp hpp hTwo hFive c
  obtain ⟨β,hβ⟩:=recenter_actions ω E h hp c
  have hB:endOn m S E h.eStable=c.T+(-β) • c.A:=by rw [hβ,add_assoc,←add_smul,add_neg_cancel,zero_smul,add_zero]
  rw [hB]
  exact guards_shift c.A c.T c.w (-β) hh
#print axioms original_generator_guards_five
end P10NativeGuardOriginal

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W
variable {m:Mul K V}{E N p:V}{S:Submodule K V}

theorem original_plenary_rank_at_most_ten_five
    (m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (hIdem:∃p:V,ω p=1∧m p p=p):
    PlenaryAt m ω 10:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω E N S h p hp
  have hh:=actual_chart_guards_five ω h hp hpp hTwo hFive c
  exact original10_given_words_five ω E h hp hpp c hTwo hFive hh.1 hh.2
#print axioms original_plenary_rank_at_most_ten_five
end P10NativeGuardOriginal

namespace P10NativeGuardOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open P10NativeGuardGeneration P10NativeFormalCancellation P10NativeGuardCornerPencil
open P10NativeGuardCoefficients P10NativeGuardPencilTransport P10NativeGuardScalarPolys
open P10NativeGuardRepeatedResult P10NativeGuardDistinctResult P10NativeGuardPencilCases
open P10NativeGuardWordFinish P10NativeGuardRepeatedEps
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open Polynomial
open scoped Polynomial
variable {K W V:Type*}[Field K][AddCommGroup W][Module K W][AddCommGroup V][Module K V]
local notation "Ew"=>Module.End K W
variable {m:Mul K V}{E N p:V}{S:Submodule K V}

theorem original_nonzero_plenary_annihilator_ten_five
    (ω:V→ₗ[K]K)(h:Conditions m ω E N S)(hp:ω p=1)(hpp:m p p=p)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(c:Chart m N p S)(hq:2*c.ε≠0):
    ∃P:K[X],P.Monic∧P.natDegree=10∧∀x:V,ω x=1→
      ∑i∈Finset.range (P.natDegree+1),P.coeff i • plenary m x i=0:=by
  have hh:=actual_chart_guards_five ω h hp hpp hTwo hFive c
  exact original_nonzero10_given_words_five ω E h hp hpp c hTwo hFive hq hh.1 hh.2
#print axioms original_nonzero_plenary_annihilator_ten_five
end P10NativeGuardOriginal
