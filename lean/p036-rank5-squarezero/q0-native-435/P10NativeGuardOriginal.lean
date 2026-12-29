import P10NativeGuardDistinctResult
import P10NativeGuardRepeatedResult
import P10NativeGuardGeneration
import P10NativeConditionalOriginal

/-! UNCOMPILED final true original-word and plenary-rank wrapper using
actual Q0Native Conditions (rank, actual generator, stable square-zero
W, codimension-one quotient). Every algebraic guard is supplied by
the direct p-chart proof, not a new original hypothesis. -/
noncomputable section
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

/-- Exact exhaustiveness: either neither possible crossing value is a
root (no split needed), or one is a root and its other root belongs
to K by the actual quadratic factor identity. -/
theorem guards_from_actual_pencil(T A:Ew)(v w:W)(ε p1 p0:K)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hd:2*ε-1≠0)
    (hA3:(A^3) w=0)
    (hOp:∀u:K,opValue T A ε p1 p0 u=0)
    (hSource:∀u:K,u≠0→sourceValue T A ε p1 p0 v w u=0)
    (hGen:Generated A T (trueSeedV T A v w ε) (trueSeedW A v w ε)):
    BothGuards A T w:=by
  have hP:=actual_formal_P2 T A v w ε p1 p0 hTwo hThree hd hA3 hOp hSource hGen
  have hF:=actual_formal_operator T A ε p1 p0 hTwo hThree hOp
  have split_case(r:K)(hr:pval p1 p0 r=0):BothGuards A T w:=by
    let s:= -p1-r
    have hTail:tail p1 p0=(X-C r)*(X-C s):=tail_factor p1 p0 r hr
    by_cases hrs:r=s
    · have hRep:tail p1 p0=(X-C r)^2:=by rw [hTail,←hrs,pow_two]
      exact repeated_guards T A v w ε r p1 p0 hRep hTwo hThree hd hA3 hP hF hSource hGen
    · exact distinct_guards T A v w ε p1 p0 r s hTail hrs hTwo hThree hd hA3 hP hF hOp hSource
  by_cases he:pval p1 p0 ε=0
  · exact split_case ε he
  by_cases hh:pval p1 p0 (1/2)=0
  · exact split_case (1/2) hh
  have hZero:=no_cross_P T A ε p1 p0 hTwo hd he hh hP hF
  obtain ⟨ho,hw⟩:=zero_P_gaps T A p1 p0 w hZero
  exact guards_of_gaps A T w ho hw

variable {m:Mul K V}{E N p:V}{S:Submodule K V}

/-- The actual p-chart with quotient lift E−p has the true guards. -/
theorem normalized_chart_guards(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hEq:E=p+N)(hp:ω p=1)(hpp:m p p=p)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(c:Chart m N p S):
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
  exact guards_from_actual_pencil c.T c.A c.v c.w c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε))
    hTwo hThree hd hA3 hOp hSource hGen

/-- Rescaling the quotient lift multiplies a word by a^count(A). -/
theorem word_rescale(A T:Ew)(a:K)(l:List Bool):
    word (a • A) T l=a^(l.count true) • word A T l:=by
  induction l with
  | nil=>simp [word]
  | cons b l ih=>
    cases b
    · have he:(false::l).count true=l.count true:=by simp
      rw [word,word]
      change T*word (a • A) T l = a^((false::l).count true) • (T*word A T l)
      rw [he,ih,mul_smul_comm]
    · have he:(true::l).count true=l.count true+1:=by simp
      rw [word,word]
      change (a • A)*word (a • A) T l = a^((true::l).count true) • (A*word A T l)
      rw [he,ih,smul_mul_assoc,mul_smul_comm,
        smul_smul,pow_succ,mul_comm a]

/-- The second seed transforms by w'=a² w+2a A z. Its extra term is
killed by the already derived three-A operator guard. -/
theorem guards_descend_lift(A T:Ew)(w z:W)(a:K)(ha:a≠0)
    (h:BothGuards (a • A) T (a^2 • w+(2*a) • A z)):
    BothGuards A T w:=by
  have hop:∀l:List Bool,3≤l.count true→word A T l=0:=by
    intro l hl
    have hh:=h.1 l hl
    rw [word_rescale] at hh
    exact cancel_scalar _ (pow_ne_zero _ ha) _ hh
  constructor
  · exact hop
  · intro l hl
    have hh:=h.2 l hl
    rw [word_rescale,LinearMap.smul_apply] at hh
    have hh':word A T l (a^2 • w+(2*a) • A z)=0:=
      cancel_scalar _ (pow_ne_zero _ ha) _ hh
    have hKill:word A T l (A z)=0:=by
      have he:=hop (l++[true]) (by simp [List.count_append];omega)
      rw [word_append] at he
      have hz:=congrArg (fun a:Ew=>a z) he
      simpa [word,letter,Module.End.mul_apply] using hz
    rw [map_add,map_smul,map_smul,hKill,smul_zero,add_zero] at hh'
    exact cancel_scalar _ (pow_ne_zero _ ha) _ hh'

/-- Exact transport of the normalized chart to any original quotient
lift. There is no assumption about a basis or an arbitrary
scalar-extension representation of the algebra. -/
theorem actual_chart_guards(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (c:Chart m N p S):BothGuards c.A c.T c.w:=by
  have hn:=normalize_lift m ω E N p S h hp hpp
  let N':=E-p
  have hEq:E=p+N':=by dsimp [N'];abel
  obtain ⟨c'⟩:=chart_exists m ω E N' S hn p hp
  have hh:=normalized_chart_guards ω hn hEq hp hpp hTwo hThree c'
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

/-- Strong original-generator word theorem at exactly the original
lift and original E-action, not merely a p-origin coordinate bound. -/
theorem original_generator_guards(ω:V→ₗ[K]K)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (c:Chart m N p S):
    BothGuards c.A (endOn m S E h.eStable) c.w:=by
  have hh:=actual_chart_guards ω h hp hpp hTwo hThree c
  obtain ⟨β,hβ⟩:=recenter_actions ω E h hp c
  have hB:endOn m S E h.eStable=c.T+(-β) • c.A:=by rw [hβ,add_assoc,←add_smul,add_neg_cancel,zero_smul,add_zero]
  rw [hB]
  exact guards_shift c.A c.T c.w (-β) hh

/-- Actual original P10 main theorem. Literal PlenaryAt uses index
zero=x^[1]. In the q=0 branch the prior same-pin sharp rank-five
proof supplies padding; for q≠0, the original paired-operator
construction supplies the monic degree-ten polynomial. -/
theorem original_plenary_rank_at_most_ten
    (m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hIdem:∃p:V,ω p=1∧m p p=p):
    PlenaryAt m ω 10:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω E N S h p hp
  have hh:=actual_chart_guards ω h hp hpp hTwo hThree c
  exact original10_given_words ω E h hp hpp c hTwo hThree hh.1 hh.2

/-- Preserve the constructive degree-ten polynomial statement in the
nonzero quotient case, rather than reporting only existential
recurrence coefficients. -/
theorem original_nonzero_plenary_annihilator_ten
    (ω:V→ₗ[K]K)(h:Conditions m ω E N S)(hp:ω p=1)(hpp:m p p=p)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(c:Chart m N p S)(hq:2*c.ε≠0):
    ∃P:K[X],P.Monic∧P.natDegree=10∧∀x:V,ω x=1→
      ∑i∈Finset.range (P.natDegree+1),P.coeff i • plenary m x i=0:=by
  have hh:=actual_chart_guards ω h hp hpp hTwo hThree c
  exact original_nonzero10_given_words ω E h hp hpp c hTwo hThree hq hh.1 hh.2

#print axioms guards_from_actual_pencil
#print axioms actual_chart_guards
#print axioms original_generator_guards
#print axioms original_plenary_rank_at_most_ten
#print axioms original_nonzero_plenary_annihilator_ten
end P10NativeGuardOriginal
