import P036F3PointwiseNilLift
import P10NativeGuardCoefficients
import P036F3PointwiseOriginal
/- UNCOMPILED original fourteen upper: only two repeated-root row
   annihilators replaced; seven historical rows are reused exactly.
   No claim sharpness or unrestricted characteristic-3 result. -/
noncomputable section
namespace P036F3PointwiseNil
open P10NativeGuardCoefficients
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart P036F3PointwiseOriginal
open scoped BigOperators
variable {V:Type*}[AddCommGroup V][Module F V]
variable {m:Q0Native.Mul F V}{ω:V→ₗ[F]F}{E N p:V}{S:Submodule F V}
theorem actual_A4(h:Conditions m ω E N S)(c:Chart m N p S):c.A^4=0:=by
  have hA3:=actual_A3_w ω E h c
  obtain ⟨co,hco⟩:=rank_pad m ω h.rank
  apply LinearMap.ext
  intro y
  let x:=N+y.1
  have hx:ω x=0:=by
    dsimp [x];rw [map_add,h.split.weightN,show ω y.1=0 from h.split.Wker y.2,add_zero]
  have hpp:pp m x 4=0:=by
    have hh:=hco x
    have hz:∀i:Nat,i<4→(co i*(ω x)^(4-i)) • pp m x i=0:=by
      intro i hi
      have hn:4-i≠0:=by omega
      simp [hx,zero_pow hn]
    rw [Finset.sum_eq_zero (fun i hi=>hz i (Finset.mem_range.mp hi)),add_zero] at hh
    exact hh
  have hsq:m x x=(c.w+(2:F) • c.A y).1:=by
    dsimp [x]
    simp only [map_add,LinearMap.add_apply]
    rw [h.comm y.1 N,c.nn,←c.actionA y,h.Wsquare y.1 y.2 y.1 y.2,add_zero]
    simp [two_smul] <;> abel
  have hmul(z:S):m x z.1=(c.A z).1:=by
    dsimp [x]
    rw [map_add,LinearMap.add_apply,←c.actionA z,h.Wsquare y.1 y.2 z.1 z.2,add_zero]
  have hp4:pp m x 4=((c.A^3) (c.w+(2:F) • c.A y)).1:=by
    change m x (m x (m x (m x x)))=_
    rw [hsq,hmul,hmul,hmul]
    simp [pow_succ',Module.End.mul_apply,Module.End.one_apply]
  have hW:(c.A^3) (c.w+(2:F) • c.A y)=0:=by
    apply Subtype.ext
    simpa [hp4] using hpp
  rw [map_add,map_smul,hA3,zero_add,←Module.End.mul_apply,←pow_succ] at hW
  exact (smul_eq_zero.mp hW).resolve_left (by decide)

theorem original_eps_one14 (h:Conditions m ω E N S)(hp:ω p=1)
    (hpp:m p p=p)(c:Chart m N p S)(he:c.ε=1):PlenaryAt m ω 14:=by
  have hq := nonunit m ω E N S h p hp hpp c
  obtain ⟨c2,c1,c0,hc⟩:=actual_cubic ω E h hp hpp c
  have hr:=root_scalar c c2 c1 c0 hc hq
  let p1:=c2+c.ε
  let p0:=c1+c.ε*(c2+c.ε)
  have hOp(u:F):
      ev (c.T+u • c.A) (Ppoly p0 p1)*(u • c.A+1-(c.T+u • c.A)*(c.T+u • c.A))=0:=by
    have hh:opValue c.T c.A c.ε p1 p0 u=0:=actual_operator c c2 c1 c0 hc hr u
    rw [he,op_eq] at hh
    exact hh
  have ht0:ev c.T (Ppoly p0 p1)*(1-c.T*c.T)=0:=by
    simpa [] using hOp 0
  have ht1:ev (c.T+c.A) (Ppoly p0 p1)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by
    simpa [] using hOp 1
  have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
  have htn:ev (c.T-c.A) (Ppoly p0 p1)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
    have hh:=hOp (-1)
    rw [hNA] at hh
    simpa [sub_eq_add_neg] using hh
  obtain ⟨hz,hpos,hneg⟩:=all_rows14 p0 p1 c.T c.A (actual_A4 h c) ht0 ht1 htn
  have hkill(u:F):ev (B c u) (rowL14 p0 p1)=0:=by
    rcases field_cases u with h0|h1|hn
    · rw [h0]; simpa [B,D] using hz
    · rw [h1]
      change ev ((c.T+(-1:F) • c.A)*(c.T+(1:F) • c.A)) (rowL14 p0 p1)=0
      rw [hNA,one_smul,← sub_eq_add_neg]
      exact hpos
    · rw [hn]
      change ev ((c.T+(-(-1:F)) • c.A)*(c.T+(-1:F) • c.A)) (rowL14 p0 p1)=0
      rw [neg_neg,hNA,one_smul,← sub_eq_add_neg]
      exact hneg
  let l:=recurrenceCoeffs (rowL14 p0 p1)
  have hs:0<l.length ∧ l.length≤15 ∧ l.getD (l.length-1) 0=1:=
    row_recurrence_shape14 p0 p1
  obtain ⟨hlenPos,hlenMax,hlast0⟩:=hs
  let d:=l.length-1
  have hlen:l.length=d+1:=by dsimp [d]; omega
  have hd:d≤14:=by dsimp [d]; omega
  have hlast:l.getD d 0=1:=hlast0
  have hrec:PlenaryAt m ω d:=by
    refine ⟨fun i=>l.getD i 0,?_⟩
    intro x hx
    obtain ⟨u,y,rfl⟩:=point_exists ω E N S h.split p hp x hx
    have hh:=chart_annihilator c he hpp h.comm h.Wsquare u y (rowL14 p0 p1) (hkill u)
    change ∑i∈Finset.range l.length,(l.getD i 0) • plenary m (point p N S u y) i=0 at hh
    rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
    exact hh
  exact pad_to m ω h.baric hrec hd

theorem original_f3_plenary_at_most_fourteen
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(E N:V)(S:Submodule F V)
    (h:Conditions m ω E N S)
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 14:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω E N S h p hp
  rcases field_cases c.ε with hz|ho|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω E N S h (q0_intrinsic ω E h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 (by decide)
  · exact original_eps_one14 h hp hpp c ho
  · exfalso
    apply nonunit m ω E N S h p hp hpp c
    rw [hn]
    decide

#print axioms original_eps_one14
#print axioms original_f3_plenary_at_most_fourteen

end P036F3PointwiseNil
