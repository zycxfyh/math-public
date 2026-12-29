import P036F3PointwiseChart
import P10NativeConditionalOriginal

/- UNCOMPILED original semantic wrapper over exactly F3. Does not require
   the three-A word guard, five distinct elements, or formal coefficient
   inference. Old actual chart/cubic/pointwise operator and q0 reused. -/
noncomputable section
namespace P036F3PointwiseOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeConditionalOriginal
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseChart
open scoped BigOperators

variable {V W:Type*}[AddCommGroup V][Module F V][AddCommGroup W][Module F W]

theorem field_cases (u:F):u=0∨u=1∨u=(-1:F):=by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem eval_eq_quad (X:Module.End F W)(p1 p0:F):
    ev X (Ppoly p0 p1)=quad X p1 p0:=by
  rw [eval_quad,quad,pow_two]
  simp [sc,Algebra.algebraMap_eq_smul_one,smul_mul_assoc]

theorem op_eq (T A:Module.End F W)(p1 p0 u:F):
    opValue T A 1 p1 p0 u=
      ev (T+u • A) (Ppoly p0 p1)*(u • A+1-(T+u • A)*(T+u • A)):=by
  have h2:(2:F)=-1:=by decide
  have ho:(2:F)*1-1=1:=by decide
  unfold opValue
  dsimp only
  rw [←eval_eq_quad,ho,one_mul,one_smul,h2,neg_one_smul]
  have hj (X:Module.End F W):(X-1)*(-X-1)=1-X*X:=by noncomm_ring
  rw [hj,add_sub_assoc]

theorem pad_to (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(hb:Baric m ω){r n:Nat}
    (h:PlenaryAt m ω r)(hle:r≤n):PlenaryAt m ω n:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hle
  rw [hk]
  clear hk
  induction k with
  | zero=>simpa using h
  | succ k ih=>exact plenary_succ m ω hb ih

variable {m:Q0Native.Mul F V}{ω:V→ₗ[F]F}{E N p:V}{S:Submodule F V}

theorem original_eps_one (h:Conditions m ω E N S)(hp:ω p=1)
    (hpp:m p p=p)(c:Chart m N p S)(he:c.ε=1):PlenaryAt m ω 20:=by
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
  let r:=rowFor p0 p1
  have hi:r.p0=p0 ∧ r.p1=p1:=rowFor_indices p0 p1
  have hg:good r=true:=rowFor_good p0 p1
  have ht0:ev c.T (Ppoly r.p0 r.p1)*(1-c.T*c.T)=0:=by
    simpa [hi.1,hi.2] using hOp 0
  have ht1:ev (c.T+c.A) (Ppoly r.p0 r.p1)*(c.A+1-(c.T+c.A)*(c.T+c.A))=0:=by
    simpa [hi.1,hi.2] using hOp 1
  have hNA:(-1:F) • c.A= -c.A:=neg_one_smul F c.A
  have htn:ev (c.T-c.A) (Ppoly r.p0 r.p1)*(-c.A+1-(c.T-c.A)*(c.T-c.A))=0:=by
    have hh:=hOp (-1)
    rw [hNA] at hh
    simpa [hi.1,hi.2,sub_eq_add_neg] using hh
  obtain ⟨hz,hpos,hneg⟩:=all_three_operators r hg c.T c.A ht0 ht1 htn
  have hkill(u:F):ev (B c u) r.L=0:=by
    rcases field_cases u with h0|h1|hn
    · rw [h0]; simpa [B,D] using hz
    · rw [h1]
      change ev ((c.T+(-1:F) • c.A)*(c.T+(1:F) • c.A)) r.L=0
      rw [hNA,one_smul,← sub_eq_add_neg]
      exact hpos
    · rw [hn]
      change ev ((c.T+(-(-1:F)) • c.A)*(c.T+(-1:F) • c.A)) r.L=0
      rw [neg_neg,hNA,one_smul,← sub_eq_add_neg]
      exact hneg
  let l:=recurrenceCoeffs r.L
  have hs:0<l.length ∧ l.length≤21 ∧ l.getD (l.length-1) 0=1:=
    row_recurrence_shape p0 p1
  obtain ⟨hlenPos,hlenMax,hlast0⟩:=hs
  let d:=l.length-1
  have hlen:l.length=d+1:=by dsimp [d]; omega
  have hd:d≤20:=by dsimp [d]; omega
  have hlast:l.getD d 0=1:=hlast0
  have hrec:PlenaryAt m ω d:=by
    refine ⟨fun i=>l.getD i 0,?_⟩
    intro x hx
    obtain ⟨u,y,rfl⟩:=point_exists ω E N S h.split p hp x hx
    have hh:=chart_annihilator c he hpp h.comm h.Wsquare u y r.L (hkill u)
    change ∑i∈Finset.range l.length,(l.getD i 0) • plenary m (point p N S u y) i=0 at hh
    rw [hlen,Finset.sum_range_succ,hlast,one_smul,add_comm] at hh
    exact hh
  exact pad_to m ω h.baric hrec hd

theorem original_f3_plenary_at_most_twenty
    (m:Q0Native.Mul F V)(ω:V→ₗ[F]F)(E N:V)(S:Submodule F V)
    (h:Conditions m ω E N S)
    (hIdem:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 20:=by
  obtain ⟨p,hp,hpp⟩:=hIdem
  obtain ⟨c⟩:=chart_exists m ω E N S h p hp
  rcases field_cases c.ε with hz|ho|hn
  · have hTwo:(2:F)≠0:=by decide
    have hq:2*c.ε=0:=by simp [hz]
    have h5:=q0_upper m ω E N S h (q0_intrinsic ω E h hp c hTwo hq) ⟨p,hp,hpp⟩
    exact pad_to m ω h.baric h5 (by decide)
  · exact original_eps_one h hp hpp c ho
  · exfalso
    apply nonunit m ω E N S h p hp hpp c
    rw [hn]
    decide

#print axioms original_eps_one
#print axioms original_f3_plenary_at_most_twenty
end P036F3PointwiseOriginal
