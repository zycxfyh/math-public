import P036F3PointwiseSequence
import P10NativeChart
import Mathlib.Algebra.Field.ZMod

/- UNCOMPILED. Literal two-step dynamics in the already verified native
   weight-one chart. Only ε=1 over F3: q=2=−1. -/
noncomputable section
namespace P036F3PointwiseChart
instance : Fact (Nat.Prime 3):=⟨by decide⟩
open Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound
open scoped BigOperators

variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

def B (c:Chart m N p S)(u:F):Module.End F S := D c (-u)*D c u

def G(c:Chart m N p S)(u:F)(y:S):S:=
  (chartStep c (chartStep c (u,y))).2

def ys(c:Chart m N p S)(u:F)(y:S):Nat→S
  | 0=>y
  | i+1=>G c u (ys c u y i)

theorem step_first_neg(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S):
    (chartStep c (u,y)).1=-u:=by
  have h2:(2:F)=-1:=by decide
  simp [chartStep,he,h2]

theorem two_step_pair(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S):
    chartStep c (chartStep c (u,y))=(u,G c u y):=by
  apply Prod.ext
  · have hp:chartStep c (u,y)=(-u,(chartStep c (u,y)).2):=
      Prod.ext (step_first_neg c he u y) rfl
    rw [hp,step_first_neg c he]
    simp
  · rfl

theorem step_diff(c:Chart m N p S)(u:F)(y z:S):
    (chartStep c (u,y)).2-(chartStep c (u,z)).2=(2:F) • D c u (y-z):=by
  simp [chartStep,D,LinearMap.add_apply,LinearMap.smul_apply,map_sub,smul_sub] <;> module

theorem two_step_diff(c:Chart m N p S)(he:c.ε=1)(u:F)(y z:S):
    G c u y-G c u z=B c u (y-z):=by
  have hy:chartStep c (u,y)=(-u,(chartStep c (u,y)).2):=
    Prod.ext (step_first_neg c he u y) rfl
  have hz:chartStep c (u,z)=(-u,(chartStep c (u,z)).2):=
    Prod.ext (step_first_neg c he u z) rfl
  unfold G
  rw [hy,hz,step_diff,step_diff]
  have h4:(2:F)*2=1:=by decide
  rw [map_smul,smul_smul,h4,one_smul]
  rfl

theorem delta_step(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S)(i:Nat):
    (ys c u y (i+2)-ys c u y (i+1))=
      B c u (ys c u y (i+1)-ys c u y i):=by
  change G c u (ys c u y (i+1))-G c u (ys c u y i)=_
  exact two_step_diff c he u _ _

theorem plenary_even(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(u:F)(y:S)(i:Nat):
    plenary m (point p N S u y) (2*i)=point p N S u (ys c u y i):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [show 2*(i+1)=2*i+2 by omega]
    change m (m (plenary m (point p N S u y) (2*i))
        (plenary m (point p N S u y) (2*i)))
        (m (plenary m (point p N S u y) (2*i))
        (plenary m (point p N S u y) (2*i)))=_
    rw [ih,square_chart c hpp hcomm hWW (u,ys c u y i),
      square_chart c hpp hcomm hWW (chartStep c (u,ys c u y i)),two_step_pair c he]
    rfl

theorem ambient_diff(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(u:F)(y:S)(i:Nat):
    plenary m (point p N S u y) (2*i+2)-plenary m (point p N S u y) (2*i)=
      S.subtype (ys c u y (i+1)-ys c u y i):=by
  rw [show 2*i+2=2*(i+1) by omega,
    plenary_even c he hpp hcomm hWW,plenary_even c he hpp hcomm hWW]
  simp [point,injN,Submodule.coe_sub] <;> abel

theorem chart_annihilator(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)(u:F)(y:S)(l:P)
    (hkill:ev (B c u) l=0):
    ∑i∈Finset.range (recurrenceCoeffs l).length,
      ((recurrenceCoeffs l).getD i 0) • plenary m (point p N S u y) i=0:=by
  let g (i:Nat):S:=ys c u y (i+1)-ys c u y i
  exact actual_sequence_relation l (B c u)
    (fun i=>plenary m (point p N S u y) i) g S.subtype
    (fun i=>delta_step c he u y i) (fun i=>ambient_diff c he hpp hcomm hWW u y i) hkill

end P036F3PointwiseChart
