import P036F3IrreducibleTransfer
/- UNCOMPILED. A reusable original chosen cubic-difference premise and
   three irreducible F3 row cases. No extra hypothesis on dimension/nil. -/
noncomputable section
namespace P036F3Irreducible
open Q0Native P10NativeChart P10NativeTrainBridge
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]

def ChosenPrincipalCubic (m:Q0Native.Mul K V)(ω:V→ₗ[K]K)(c2 c1 c0:K):Prop:=
  ∀x:V,ω x=1→
    pp m x 4-pp m x 3+c2 • (pp m x 3-pp m x 2)+
    c1 • (pp m x 2-pp m x 1)+c0 • (pp m x 1-pp m x 0)=0

variable {m:Q0Native.Mul K V}{ω:V→ₗ[K]K}{E N p:V}{S:Submodule K V}

theorem chosen_cubic_chart (h:Conditions m ω E N S)(c2 c1 c0:K)
    (hRow:ChosenPrincipalCubic m ω c2 c1 c0)(hp:ω p=1)
    (hpp:m p p=p)(c:Chart m N p S):Cubic c c2 c1 c0:=by
  intro u y
  let x:=point p N S u y
  have hx:ω x=1:=point_weight ω E N S h.split p hp u y
  have hh:=hRow x hx
  have hd:m x x-x=injN N S (defect c u y):=
    defect_chart c hpp h.comm h.Wsquare u y
  rw [principal_diff m x 3,principal_diff m x 2,principal_diff m x 1,
    principal_diff m x 0,hd,pair_pow c h.comm h.Wsquare u y (defect c u y) 3,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 2,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 1,
    pair_pow c h.comm h.Wsquare u y (defect c u y) 0] at hh
  apply injN_injective N S h.split.n_not
  simpa [map_add,map_smul,map_zero,pow_zero,Module.End.one_apply,pow_one] using hh

section F3
variable {U:Type*}[AddCommGroup U][Module F U]
variable {a:Q0Native.Mul F U}{wt:U→ₗ[F]F}{e n p0t:U}{S0:Submodule F U}

theorem original_irreducible_rows_eight
    (a:Q0Native.Mul F U)(wt:U→ₗ[F]F)(e n:U)(S0:Submodule F U)
    (h:Conditions a wt e n S0)(p0 p1:F)(hi:IsIrrRow p0 p1)
    (hRow:ChosenPrincipalCubic a wt (p1-1) (p0-p1) (-p0))
    (hIdem:∃p:U,wt p=1∧a p p=p):PlenaryAt a wt 8:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists a wt e n S0 h p hp
  have hc:=chosen_cubic_chart h (p1-1) (p0-p1) (-p0) hRow hp hpp c
  have hq:=nonunit a wt e n S0 h p hp hpp c
  have hr:=root_scalar c _ _ _ hc hq
  have he:c.ε=1:=by
    rcases field_cases c.ε with hz|ho|hn
    · exfalso
      have hp0:p0≠0:=by rcases hi with ⟨h0,_⟩|⟨h0,_⟩ <;> rw [h0] <;> decide
      apply hp0
      simpa [hz] using hr
    · exact ho
    · exfalso;apply hq;rw [hn];decide
  have hOp(u:F):
      ev (c.T+u • c.A) (Ppoly p0 p1)*(u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
    have hh:=actual_operator c _ _ _ hc hr u
    rw [he] at hh
    simpa [op_eq] using hh
  have ht0:ev c.T (Ppoly p0 p1)*(1-c.T*c.T)=0:=by simpa using hOp 0
  have ht1:ev (c.T+c.A) (Ppoly p0 p1)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by simpa using hOp 1
  have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
  have htn:ev (c.T-c.A) (Ppoly p0 p1)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
    have hh:=hOp (-1)
    rw [hNA] at hh
    simpa [sub_eq_add_neg] using hh
  obtain ⟨hz,hpos,hneg⟩:=irreducible_rows p0 p1 hi c.T c.A ht0 ht1 htn
    (P036F3PointwiseNil.actual_A4 h c)
  have hkill(u:F):ev (B c u) (rowL p0 p1)=0:=by
    rcases field_cases u with h0|h1|hn
    · rw [h0];simpa [B,D] using hz
    · rw [h1]
      change ev ((c.T+(-1:F) • c.A)*(c.T+(1:F) • c.A)) (rowL p0 p1)=0
      rw [hNA,one_smul,←sub_eq_add_neg]
      exact hpos
    · rw [hn]
      change ev ((c.T+(-(-1:F)) • c.A)*(c.T+(-1:F) • c.A)) (rowL p0 p1)=0
      rw [neg_neg,hNA,one_smul,←sub_eq_add_neg]
      exact hneg
  let l:=recurrenceCoeffs (rowL p0 p1)
  obtain ⟨hlen,hlast⟩:=recurrence_shape p0 p1 hi
  refine ⟨fun i=>l.getD i 0,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists wt e n S0 h.split p hp x hx
  have hh:=chart_annihilator c he hpp h.comm h.Wsquare u y (rowL p0 p1) (hkill u)
  change ∑i∈Finset.range l.length,(l.getD i 0) • plenary a (point p n S0 u y) i=0 at hh
  rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
  exact hh

#print axioms chosen_cubic_chart
#print axioms original_irreducible_rows_eight
end F3
end P036F3Irreducible
