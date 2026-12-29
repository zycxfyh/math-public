import P10NativeTrainBridge
import P10NativeCore

/-! Actual literal recurrence from the independent generic P10 engine.
The ONLY substantive remaining hypothesis is the 3-A / 2-A seed word
condition for the actual p-chart actions. Everything else is derived
from the native original structural assumptions and true idempotency.
This file is a static candidate, not a claim of full original theorem. -/
noncomputable section
namespace P10NativeConditionalOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance Polynomial
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]
variable {m:Mul K V}{N p:V}{S:Submodule K V}

/-- Exact chart iteration convention, with the actual original
plenary indexing 0=x^[1]. -/
theorem iter_step(A C:Module.End K S)(q:K)(v w:S)(i:ℕ)(u:K×S):
    iter A C q v w (i+1) u=step A C q v w (iter A C q v w i u):=by
  induction i generalizing u with
  | zero=>rfl
  | succ i ih=>
    change iter A C q v w (i+1) (step A C q v w u)=
      step A C q v w (iter A C q v w i (step A C q v w u))
    exact ih _

theorem plenary_chart(c:Chart m N p S)(hpp:m p p=p)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)(i:ℕ)(u:K×S):
    let z:=iter c.A ((2:K) • c.T) (2*c.ε) c.v c.w i u
    plenary m (point p N S u.1 u.2) i=point p N S z.1 z.2:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    dsimp only
    rw [plenary,ih,square_chart c hpp hcomm hWW,iter_step]
    rfl

theorem finite_sum_point(P:K[X])(hp:P.eval 1=0)(z:ℕ→K×S)
    (hz:∑i∈Finset.range (P.natDegree+1),P.coeff i • z i=0):
    ∑i∈Finset.range (P.natDegree+1),P.coeff i • point p N S (z i).1 (z i).2=0:=by
  have hsum:∑i∈Finset.range (P.natDegree+1),P.coeff i=0:=by
    simpa [eval_eq_sum_range] using hp
  simp only [point,smul_add,Finset.sum_add_distrib,Prod.mk.eta]
  rw [←Finset.sum_smul,hsum,zero_smul,zero_add]
  simp only [←map_smul,←map_sum,hz,map_zero]

/-- Intrinsic zero quotient guard follows from q=0 (in characteristic
not 2) for the p-chart, so the already verified q0 theorem is reused. -/
theorem q0_intrinsic(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(c:Chart m N p S)(hTwo:(2:K)≠0)(hq:2*c.ε=0):m E N∈S:=by
  have hε:c.ε=0:=(mul_eq_zero.mp hq).resolve_left hTwo
  have hPN:m p N∈S:=by rw [c.pn,hε,zero_smul,zero_add];exact c.v.2
  have hEP:E-p∈LinearMap.ker ω:=by
    change ω (E-p)=0
    rw [map_sub,h.split.weightE,hp,sub_self]
  have he:m E N=m p N+m (E-p) N:=by
    simp [map_sub,LinearMap.sub_apply] <;> abel
  rw [he]
  exact S.add_mem hPN (h.Nsquare (E-p) hEP N h.split.weightN)

theorem original_nonzero10_given_words(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hq0:2*c.ε≠0)
    (hop:∀l:List Bool,3≤l.count true→word c.A c.T l=0)
    (hw:Nil c.A c.T 2 c.w):
    ∃P:K[X],P.Monic∧P.natDegree=10∧
      ∀x:V,ω x=1→
        ∑i∈Finset.range (P.natDegree+1),P.coeff i • plenary m x i=0:=by
  have hq1:=nonunit m ω E N S h p hp hpp c
  obtain ⟨c2,c1,c0,hCubic⟩:=actual_cubic ω E h hp hpp c
  have hr:=root_scalar c c2 c1 c0 hCubic hq1
  have hTail:=actual_tail c c2 c1 c0 hCubic hTwo
  have hOp(u:K):opValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) u=0:=
    actual_operator c c2 c1 c0 hCubic hr u
  have hSrc(u:K)(hu:u≠0):sourceValue c.T c.A c.ε (c2+c.ε) (c1+c.ε*(c2+c.ε)) c.v c.w u=0:=
    actual_source c c2 c1 c0 hCubic hr u hu
  have hGen:=projected_recurrence10 c.A c.T 0 c.ε c2 c1 c0 c.v c.w hTwo hThree hq0 hq1 hr
    (by simpa using hOp) (by simpa using hSrc) (by simpa using hTail) hop hw
  simp only [zero_smul,add_zero] at hGen
  obtain ⟨hm,hd,hOne,hRec⟩:=hGen
  let P:=plenaryP10 (2*c.ε) c.ε c2 c1 c0
  refine ⟨P,hm,hd,?_⟩
  intro x hx
  obtain ⟨u,y,rfl⟩:=point_exists ω E N S h.split p hp x hx
  let z (i:ℕ):=iter c.A ((2:K) • c.T) (2*c.ε) c.v c.w i (u,y)
  have heq (i:ℕ):plenary m (point p N S u y) i=point p N S (z i).1 (z i).2:=
    plenary_chart c hpp h.comm h.Wsquare i (u,y)
  simp only [heq]
  exact finite_sum_point P hOne z (hRec (u,y))

theorem original10_given_words(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hop:∀l:List Bool,3≤l.count true→word c.A c.T l=0)
    (hw:Nil c.A c.T 2 c.w):
    PlenaryAt m ω 10:=by
  by_cases hq:2*c.ε=0
  · have h5:=q0_upper m ω E N S h (q0_intrinsic ω E h hp c hTwo hq) ⟨p,hp,hpp⟩
    have h6:=plenary_succ m ω h.baric h5
    have h7:=plenary_succ m ω h.baric h6
    have h8:=plenary_succ m ω h.baric h7
    have h9:=plenary_succ m ω h.baric h8
    exact plenary_succ m ω h.baric h9
  · obtain ⟨P,hm,hd,hRec⟩:=original_nonzero10_given_words ω E h hp hpp c hTwo hThree hq hop hw
    refine ⟨P.coeff,?_⟩
    intro x hx
    have hh:=hRec x hx
    have hc:P.coeff P.natDegree=1:=hm
    rw [Finset.sum_range_succ,hc,one_smul,hd,add_comm] at hh
    exact hh

/-- Exact interface to the *original generator* word theorem, without
requiring it to have been reformulated in the idempotent chart. This
conditional wrapper is ready for the same-pin proof of those two guards. -/
theorem original10_given_original_words(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)
    (hop:∀l:List Bool,3≤l.count true→word c.A (endOn m S E h.eStable) l=0)
    (hw:Nil c.A (endOn m S E h.eStable) 2 c.w):
    PlenaryAt m ω 10:=by
  obtain ⟨β,hβ⟩:=recenter_actions ω E h hp c
  apply original10_given_words ω E h hp hpp c hTwo hThree
  · rw [hβ]
    exact word_guard_shift c.A (endOn m S E h.eStable) β hop
  · rw [hβ]
    exact nil_shift c.A (endOn m S E h.eStable) β 2 c.w hw

#print axioms original_nonzero10_given_words
#print axioms original10_given_words
#print axioms original10_given_original_words
end P10NativeConditionalOriginal
