import P036F3SplitFullAlgebra
import P036F3SplitNineOrbit
/- UNCOMPILED: original literal upper9 on the full common-kernel split
   row. Reuses the earlier generic affine fourth-difference proof. -/
noncomputable section
namespace P036F3SplitFull
open Q0Native P10NativeChart
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open P036F3PointwiseNil P10NativeGuardCoefficients
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{N p:V}{S:Submodule F V}

def CC(c:Chart m N p S)(u:F):Module.End F S:=B c u-1
def Zseed(c:Chart m N p S):S:=c.T ((c.A^3) c.v)-(c.A^3) c.v

theorem C_shape(c:Chart m N p S)
    (hT:c.T*c.T+c.A*c.A=1)(hanti:c.T*c.A+c.A*c.T=0)(h4:c.A^4=0)(u:F):
    (CC c u)^3=u • (c.T*c.A^3) ∧ (CC c u)^4=0:=by
  obtain ⟨h03,h04,hp3,hp4,hm3,hm4,_,_,_,_⟩:=split_operator_powers c.T c.A hT hanti h4
  rcases field_cases u with h|h|h
  · rw [h];simpa [CC,B,D] using And.intro h03 h04
  · have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
    have hCC:CC c 1=(c.T-c.A)*(c.T+c.A)-1:=by
      unfold CC B D
      rw [hNA,one_smul,←sub_eq_add_neg]
    rw [h,hCC,one_smul]
    exact ⟨hp3,hp4⟩
  · have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
    have hCC:CC c (-1)=(c.T+c.A)*(c.T-c.A)-1:=by
      unfold CC B D
      rw [neg_neg,hNA,one_smul,←sub_eq_add_neg]
    have hNL:(-1:F) • (c.T*c.A^3)= -(c.T*c.A^3):=by
      apply LinearMap.ext
      intro y
      change (-1:F) • c.T ((c.A^3) y)= -(c.T ((c.A^3) y))
      rw [neg_smul,one_smul]
    rw [h,hCC,hNL]
    exact ⟨hm3,hm4⟩

theorem step_formula(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S):
    chartStep c (u,y)=(-u,-D c u y-u • c.v+u^2 • c.w):=by
  have htwo:(2:F)=-1:=by decide
  apply Prod.ext
  · exact step_first_neg c he u y
  · simp [chartStep,D,htwo,LinearMap.add_apply,LinearMap.smul_apply,neg_smul,sub_eq_add_neg]
    <;> module

theorem G_zero_formula(c:Chart m N p S)(he:c.ε=1)(u:F):
    G c u 0=u • (D c (-u) c.v+c.v)+u^2 • (c.w-D c (-u) c.w):=by
  unfold G
  rw [step_formula c he u 0,step_formula c he (-u) _]
  simp [map_zero,map_add,map_sub,map_neg,map_smul,neg_smul,neg_sq,sub_eq_add_neg]
    <;> module

theorem C_source(c:Chart m N p S)(he:c.ε=1)
    (hT:c.T*c.T+c.A*c.A=1)(hanti:c.T*c.A+c.A*c.T=0)(h4:c.A^4=0)
    (hw:(c.A^3) c.w=0)(u:F):
    ((CC c u)^3) (G c u 0)=u^2 • Zseed c:=by
  obtain ⟨_,_,_,_,_,_,hLT,hLA,_,_⟩:=split_operator_powers c.T c.A hT hanti h4
  let L:=c.T*c.A^3
  have hTv(y:S):L (c.T y)=-((c.A^3) y):=by
    change (L*c.T) y=_
    rw [show L*c.T= -c.A^3 from hLT]
    rfl
  have hAv(y:S):L (c.A y)=0:=by
    change (L*c.A) y=0
    rw [show L*c.A=0 from hLA,LinearMap.zero_apply]
  have hDv(t:F)(y:S):L (D c t y)=-((c.A^3) y):=by
    simp [D,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,hTv,hAv]
  have hLw:L c.w=0:=by
    change c.T ((c.A^3) c.w)=0
    rw [hw,map_zero]
  have hLv:-((c.A^3) c.v)+L c.v=Zseed c:=by
    change -((c.A^3) c.v)+c.T ((c.A^3) c.v)=c.T ((c.A^3) c.v)-(c.A^3) c.v
    abel
  have hg:L (G c u 0)=u • Zseed c:=by
    rw [G_zero_formula c he]
    simp only [map_add,map_sub,map_smul,hDv,hLv,hLw,hw,neg_zero,sub_zero,smul_zero,add_zero]
  obtain ⟨hc,_⟩:=C_shape c hT hanti h4 u
  rw [hc,LinearMap.smul_apply,show c.T*c.A^3=L from rfl,hg,smul_smul,←pow_two]

theorem G_affine(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S):
    G c u y=y+CC c u y+G c u 0:=by
  have h:=two_step_diff c he u y 0
  rw [sub_zero] at h
  calc
    _=(G c u y-G c u 0)+G c u 0:=by abel
    _=B c u y+G c u 0:=by rw [h]
    _=_:=by simp [CC,LinearMap.sub_apply,Module.End.one_apply] <;> abel

theorem ys_affine(c:Chart m N p S)(he:c.ε=1)(u:F)(y:S)(i:Nat):
    ys c u y i=P036F3SplitNine.affineIter (CC c u) (G c u 0) y i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [ys,ih,G_affine c he];rfl

theorem even_fourth(c:Chart m N p S)(he:c.ε=1)
    (hpp:m p p=p)(hcomm:∀x y,m x y=m y x)
    (hWW:∀x∈S,∀y∈S,m x y=0)
    (hT:c.T*c.T+c.A*c.A=1)(hanti:c.T*c.A+c.A*c.T=0)
    (h4:c.A^4=0)(hw:(c.A^3) c.w=0)(u:F)(y:S):
    plenary m (point p N S u y) 8-(4:F) • plenary m (point p N S u y) 6+
      (6:F) • plenary m (point p N S u y) 4-(4:F) • plenary m (point p N S u y) 2+
      plenary m (point p N S u y) 0=S.subtype (u^2 • Zseed c):=by
  have h8:=plenary_even c he hpp hcomm hWW u y 4
  have h6:=plenary_even c he hpp hcomm hWW u y 3
  have h4e:=plenary_even c he hpp hcomm hWW u y 2
  have h2:=plenary_even c he hpp hcomm hWW u y 1
  have h0:=plenary_even c he hpp hcomm hWW u y 0
  change plenary m (point p N S u y) 8=point p N S u (ys c u y 4) at h8
  change plenary m (point p N S u y) 6=point p N S u (ys c u y 3) at h6
  change plenary m (point p N S u y) 4=point p N S u (ys c u y 2) at h4e
  change plenary m (point p N S u y) 2=point p N S u (ys c u y 1) at h2
  change plenary m (point p N S u y) 0=point p N S u (ys c u y 0) at h0
  rw [h8,h6,h4e,h2,h0]
  have ha:=P036F3SplitNine.affine_fourth (CC c u) (G c u 0) y
  obtain ⟨_,hC4⟩:=C_shape c hT hanti h4 u
  have hC4v:CC c u (CC c u (CC c u (CC c u y)))=0:=by
    simpa [pow_succ',Module.End.mul_apply,Module.End.one_apply] using LinearMap.congr_fun hC4 y
  have hC3d:CC c u (CC c u (CC c u (G c u 0)))=u^2 • Zseed c:=by
    simpa [pow_succ',Module.End.mul_apply,Module.End.one_apply] using C_source c he hT hanti h4 hw u
  rw [hC4v,hC3d,zero_add] at ha
  have hb:ys c u y 4-(4:F) • ys c u y 3+(6:F) • ys c u y 2-(4:F) • ys c u y 1+
    ys c u y 0=u^2 • Zseed c:=by
    simp only [ys_affine c he]
    exact ha
  calc
    _=S.subtype (ys c u y 4-(4:F) • ys c u y 3+(6:F) • ys c u y 2-
      (4:F) • ys c u y 1+ys c u y 0):=by
      simp [point,injN,map_add,map_sub,map_smul] <;> module
    _=_:=by rw [hb]

theorem full_kernel_upper_nine
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(e N:V)(S:Submodule F V)
    (h:Conditions m ω e N S)(p:V)(hp:ω p=1)(hpp:m p p=p)
    (c:Chart m N p S)(he:c.ε=1)
    (hplus:ev (c.T+c.A) (Ppoly 2 0)=0)
    (hminus:ev (c.T-c.A) (Ppoly 2 0)=0):PlenaryAt m ω 9:=by
  obtain ⟨ha,hq⟩:=kernel_relations 2 0 c.T c.A hplus hminus
  have hanti:c.T*c.A+c.A*c.T=0:=by simpa [sc] using ha
  have hT:c.T*c.T+c.A*c.A=1:=by
    apply sub_eq_zero.mp
    simpa [sc,show (2:F)=-1 by decide,sub_eq_add_neg] using hq
  have h4:=actual_A4 h c
  have hw:=actual_A3_w ω e h c
  refine ⟨P036F3SplitNine.coeff9,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists ω e N S h.split p hp x hx
  have hEven:=even_fourth c he hpp h.comm h.Wsquare hT hanti h4 hw u y
  have hOdd:=even_fourth c he hpp h.comm h.Wsquare hT hanti h4 hw (-u) (chartStep c (u,y)).2
  have hs:=square_chart c hpp h.comm h.Wsquare (u,y)
  rw [step_first_neg c he] at hs
  rw [←hs] at hOdd
  simp only [plenary_shift,neg_sq] at hOdd
  norm_num [P036F3SplitNine.coeff9,Finset.sum_range_succ] <;>
    linear_combination (norm:=module) hOdd-hEven

#print axioms full_kernel_upper_nine
end P036F3SplitFull
