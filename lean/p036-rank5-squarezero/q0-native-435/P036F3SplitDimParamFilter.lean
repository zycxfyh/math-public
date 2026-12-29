import P036F3EvenDifferenceValue
import P036F3SplitDimParamTail
/- Original sequence-valued arbitrary even difference, using the existing
   list Horner shift and no new binomial or enumeration machinery. -/
noncomputable section
namespace P036F3SplitDimParam
open Module Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3SplitFull P036F3SplitSmallDim
open scoped BigOperators
def linPow : Nat→P
  | 0=>[1]
  | n+1=>mul [2,1] (linPow n)

theorem eval_linPow {W:Type*}[AddCommGroup W][Module F W](X:Module.End F W)(k:Nat):
    ev X (linPow k)=(X-1)^k:=by
  have hlin:ev X [2,1]=X-1:=by
    simp [ev,sc,show (2:F)=-1 by decide,sub_eq_add_neg,add_comm]
  induction k with
  | zero=>simp [linPow,ev]
  | succ k ih=>rw [linPow,ev_mul,hlin,ih,pow_succ']

def filter (k:Nat)(s:F):P:=norm (mul [-s,1] (recurrenceCoeffs (linPow k)))

theorem shape_five(s:F):(filter 4 s).length=12 ∧ (filter 4 s).getD 11 0=1:=by
  fin_cases s <;> decide
theorem shape_six(s:F):(filter 5 s).length=14 ∧ (filter 5 s).getD 13 0=1:=by
  fin_cases s <;> decide

variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

theorem chart_even_value(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(k:Nat)
    (hzero:∀u:F,(CC c u)^(k+1)=0)(u:F)(y:S):
    ev (shift V) (recurrenceCoeffs (linPow k))
      (fun i=>plenary m (point p N S u y) i) 0=S.subtype (tailN c k u):=by
  let g (i:Nat):S:=ys c u y (i+1)-ys c u y i
  have hv:=actual_sequence_value (linPow k) (B c u)
    (fun i=>plenary m (point p N S u y) i) g S.subtype
    (fun i=>delta_step c he u y i)
    (fun i=>ambient_diff c he hpp hcomm hWW u y i) 0
  rw [eval_linPow] at hv
  change ev (shift V) (recurrenceCoeffs (linPow k))
    (fun i=>plenary m (point p N S u y) i) 0=
    S.subtype (((CC c u)^k) (g 0)) at hv
  have hg:g 0=CC c u y+G c u 0:=by
    change G c u y-y=_
    rw [G_affine c he]
    abel
  have hz:((CC c u)^k) (CC c u y)=0:=by
    change (((CC c u)^k)*CC c u) y=0
    rw [←pow_succ,hzero,LinearMap.zero_apply]
  rw [hg,map_add,hz,zero_add] at hv
  exact hv

theorem eval_filter_zero(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(k:Nat)
    (hzero:∀u:F,(CC c u)^(k+1)=0)(s:F)
    (hs:∀u:F,tailN c k (-u)=s • tailN c k u)(u:F)(y:S):
    ev (shift V) (filter k s) (fun i=>plenary m (point p N S u y) i) 0=0:=by
  let L:=recurrenceCoeffs (linPow k)
  let seq (i:Nat):V:=plenary m (point p N S u y) i
  have hEven:ev (shift V) L seq 0=S.subtype (tailN c k u):=
    chart_even_value c he hpp hcomm hWW k hzero u y
  have hO:=chart_even_value c he hpp hcomm hWW k hzero (-u) (chartStep c (u,y)).2
  have hsq:=square_chart c hpp hcomm hWW (u,y)
  rw [step_first_neg c he] at hsq
  rw [←hsq] at hO
  have hOdd:ev (shift V) L seq 1=S.subtype (tailN c k (-u)):=by
    rw [shift_eval_sum] at hO ⊢
    simpa [seq,L,Nat.add_comm,plenary_shift] using hO
  have hlin:ev (shift V) [-s,1]=shift V-sc s:=by
    simp [ev,sc,sub_eq_add_neg,add_comm]
  change ev (shift V) (filter k s) seq 0=0
  rw [filter,ev_normalize,ev_mul,hlin,Module.End.mul_apply,
      LinearMap.sub_apply,Pi.sub_apply,shift_apply,sc_end_apply,Pi.smul_apply]
  change ev (shift V) L seq 1-s • (ev (shift V) L seq 0)=0
  rw [hOdd,hEven,hs,map_smul,sub_self]

theorem literal_from_filter
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    (h:Conditions m ω e N S)(p:V)(hp:ω p=1)(hpp:m p p=p)
    (c:Chart m N p S)(he:c.ε=1)(k d:Nat)
    (hzero:∀u:F,(CC c u)^(k+1)=0)(s:F)
    (hs:∀u:F,tailN c k (-u)=s • tailN c k u)
    (hlen:(filter k s).length=d+1)(hlast:(filter k s).getD d 0=1):
    PlenaryAt m ω d:=by
  refine ⟨fun i=>(filter k s).getD i 0,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists ω e N S h.split p hp x hx
  have hh:=eval_filter_zero c he hpp h.comm h.Wsquare k hzero s hs u y
  rw [shift_eval_sum] at hh
  simp only [Nat.zero_add] at hh
  change ∑i∈Finset.range (filter k s).length,
    ((filter k s).getD i 0) • plenary m (point p N S u y) i=0 at hh
  rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
  exact hh
end P036F3SplitDimParam
