import P10NativeTen

/-!
Conditional generic P10 engine, exact algebraic guards visible.
This does not establish the structural-to-word implication in the
original monogenic algebra. No prior 4.38 proof object is imported.
-/
noncomputable section
namespace P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1FeatureAnnihilator
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentResonance RankFiveQ1IdempotentTenAnnihilator Polynomial
open scoped BigOperators
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- The genuine generic core of the degree-ten recurrence. Its input is
the exact pair of word annihilation facts, the actual train-tail
operator/source identities and quotient-root identity. No hidden
additional spectral or field-cardinality assumptions. -/
theorem projected_recurrence10(A B:E)(β ε c2 c1 c0:K)(v w:W)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hOp:∀u:K,opValue (B+β • A) A ε (c2+ε) (c1+ε*(c2+ε)) u=0)
    (hSource:∀u:K,u≠0→sourceValue (B+β • A) A ε (c2+ε) (c1+ε*(c2+ε)) v w u=0)
    (hTail:let T:=B+β • A
      (T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hop:∀l:List Bool,3≤l.count true→word A B l=0)
    (hw:Nil A B 2 w):
    let T:=B+β • A
    let P:=plenaryP10 (2*ε) ε c2 c1 c0
    P.Monic∧P.natDegree=10∧P.eval 1=0∧
    ∀u:K×W,∑i∈Finset.range (P.natDegree+1),P.coeff i •
      iter A ((2:K) • T) (2*ε) v w i u=0:=by
  let T:=B+β • A
  let P:=plenaryP10 (2*ε) ε c2 c1 c0
  obtain ⟨hm,hd,hOne⟩:=explicit_monic10 (2*ε) ε c2 c1 c0 hTwo
  refine ⟨hm,hd,hOne,?_⟩
  have h3:A (A (A w))=0:=by
    have hh:=congrArg (fun f:E=>f w) (hop [true,true,true] (by decide))
    simpa [word,letter,Module.End.mul_apply,Module.End.one_apply] using hh
  have hv:=constant_source T A ε (c2+ε) (c1+ε*(c2+ε)) v w h3 hTwo hThree hSource
  have hA:=feature_ann10 A T v w ε c2 c1 c0 hr hTwo hThree hq0 hq1 hTail hv hOp
  intro u
  exact recurrence A B ((2:K) • T) (2*ε) v w
    (shifted_C_stable A B β) hop hw P hA u

#print axioms projected_recurrence10
end P10NativeCore
