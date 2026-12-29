import P036F3EpsilonLiteralEight
import P10NativeGuardCoefficients
import P036F3PointwiseNilOriginal
/- UNCOMPILED literal original repeated-epsilon semantic wrapper.
   The extra row hypothesis is an actual principal difference identity,
   not assumed operator F1/F2, a formal coefficient, or joint nilpotence. -/
noncomputable section
namespace P036F3Epsilon
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeGuardGeneration
open P10NativeGuardCoefficients P10NativeFormalCancellation
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseOriginal
open P036F3EpsilonCert RankFiveQ1DoubleWord
open scoped BigOperators

variable {V:Type*}[AddCommGroup V][Module F V]

-- (M−I)^3 (x²−x)=0 at weight one; in F3 this is M³δ−δ=0.
def EpsTrainRow (m:Q0Native.Mul F V) (ω:V→ₗ[F]F):Prop:=
  ∀x:V,ω x=1→pp m x 4-pp m x 3-(pp m x 1-pp m x 0)=0

variable {m:Q0Native.Mul F V}{ω:V→ₗ[F]F}{E N p:V}{S:Submodule F V}

theorem eps_row_cubic (h:Conditions m ω E N S) (hRow:EpsTrainRow m ω)
    (hp:ω p=1) (hpp:m p p=p) (c:Chart m N p S):Cubic c 0 0 (-1):=by
  intro u y
  let x:=point p N S u y
  have hx:ω x=1:=point_weight ω E N S h.split p hp u y
  have hh:=hRow x hx
  have hd:m x x-x=injN N S (defect c u y):=
    defect_chart c hpp h.comm h.Wsquare u y
  rw [principal_diff m x 3,principal_diff m x 0,hd,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 3,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 0] at hh
  apply injN_injective N S h.split.n_not
  simpa [map_add,map_sub,map_smul,map_zero,pow_zero,Module.End.one_apply,
    zero_smul,add_zero,neg_one_smul,sub_eq_add_neg] using hh

theorem original_eps_row_eight
    (m:Q0Native.Mul F V) (ω:V→ₗ[F]F) (E N:V) (S:Submodule F V)
    (h:Conditions m ω E N S) (hRow:EpsTrainRow m ω)
    (hi:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 8:=by
  obtain ⟨p,hp,hpp⟩:=hi
  let n:=E-p
  have hn:Conditions m ω E n S:=normalize_lift m ω E N p S h hp hpp
  have hEq:E=p+n:=by dsimp [n]; abel
  obtain ⟨c⟩:=chart_exists m ω E n S hn p hp
  have hc:=eps_row_cubic hn hRow hp hpp c
  have hq:=nonunit m ω E n S hn p hp hpp c
  have hr:=root_scalar c 0 0 (-1) hc hq
  have he:c.ε=1:=by
    rcases field_cases c.ε with hz|ho|hm
    · exfalso
      have hfalse:(-1:F)≠0:=by decide
      apply hfalse
      simpa [hz] using hr
    · exact ho
    · exfalso; apply hq; rw [hm];decide
  have hTwo:(2:F)≠0:=by decide
  have h2:(2:F)=-1:=by decide
  have hOp (u:F):
      ev (c.T+u • c.A) (Ppoly 1 1)*(u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
    have hh:=actual_operator c 0 0 (-1) hc hr u
    rw [he] at hh
    simpa [op_eq] using hh
  have hsrc (u:F) (hu:u≠0):epsSource c.T c.A c.v c.w u=0:=by
    have hh:=actual_source c 0 0 (-1) hc hr u hu
    rw [he] at hh
    simp [epsSource,sourceValue,eval_eq_quad] at hh ⊢
    exact hh
  have h0:ev c.T (Ppoly 1 1)*(1-c.T*c.T)=0:=by simpa using hOp 0
  have h1:ev (c.T+c.A) (Ppoly 1 1)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by simpa using hOp 1
  have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
  have hm:ev (c.T-c.A) (Ppoly 1 1)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
    have hh:=hOp (-1); rw [hNA] at hh
    simpa [sub_eq_add_neg] using hh
  have hGen:Generated c.A c.T (epsSeedV c.T c.A c.v c.w) (epsSeedW c.A c.v c.w):=by
    have hg:=actual_generated ω hn hEq hp hpp c
    have h4:(4:F)=1:=by decide
    have hd:(2:F)*1-1=1:=by decide
    have hd':(2:F)-1=1:=by decide
    simpa [seedV,seedW,epsSeedV,epsSeedW,he,h4,hd,hd'] using hg
  have hA4:=P036F3PointwiseNil.actual_A4 hn c
  have hA3:=actual_A3_w ω E hn c
  let J:=c.T-1
  have hJ3:J^3=0:=repeat_eps_Jcube c.T c.A c.v c.w h0 h1 hm hA4 hsrc hGen
  have h12:=repeated_joint12 c.T c.A h0 h1 hm hA4 hJ3
  have ho (u:F):(H J c.A u)^2*(u • c.A+H J c.A u*(1+(2:F) • H J c.A u))=0:=by
    let X:=H J c.A u
    have hD:c.T+u • c.A=1+X:=by dsimp [X,H,J]; abel
    have hX:1-(1+X)*(1+X)=X*(1+(2:F) • X):=by
      apply LinearMap.ext
      intro z
      simp only [Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,
        LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul]
      have forceF (a b:S):((1:F) • a=b)→a=b:=by simpa
      apply forceF
      match_scalars <;> decide
    have hh:=hOp u
    rw [hD,quad_repeat,add_sub_cancel_left,add_sub_assoc,hX] at hh
    exact hh
  have hs (u:F) (hu:u≠0):
      ((H J c.A u)^2) (((1:Module.End F S)+(2:F) • H J c.A u) c.v+
      u • ((1:Module.End F S)+H J c.A u) c.w)=0:=by
    let X:=H J c.A u
    have hD:c.T+u • c.A=1+X:=by dsimp [X,H,J]; abel
    have hh:=hsrc u hu
    change ev (c.T+u • c.A) (Ppoly 1 1) ((2:F) • ((c.T+u • c.A) c.v)-c.v+u • ((c.T+u • c.A) c.w))=0 at hh
    rw [hD,quad_repeat,add_sub_cancel_left] at hh
    have he':(2:F) • ((1+X) c.v)-c.v=((1:Module.End F S)+(2:F) • X) c.v:=by
      simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,smul_add]
      match_scalars <;> decide
    rw [he'] at hh
    exact hh
  have hRel:=build_WordRel J c.A c.v c.w ho hs hA4 hA3
  have h5:=all_word_five (show c.T=1+J by dsimp [J]; abel) hGen (seed_five hRel h12)
  have hc4 (u:F): (Cop J c.A u)^4=0:=C4_zero c.A J u h5 hJ3
  have hcd (u:F): ((Cop J c.A u)^3) (eval c.A J c.v c.w (dpoly u))=0:=C3d_zero hRel h5 u
  let l:=recurrenceCoeffs [2,0,0,1]
  have hlen:l.length=9:=by decide
  have hlast:l.getD 8 0=1:=by decide
  refine ⟨fun i=>l.getD i 0,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists ω E n S hn.split p hp x hx
  have hh:=chart_literal_eight c he hpp hn.comm hn.Wsquare hc4 hcd u y
  change ∑i∈Finset.range l.length,(l.getD i 0) • plenary m (point p n S u y) i=0 at hh
  rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
  exact hh

#print axioms original_eps_row_eight
end P036F3Epsilon
