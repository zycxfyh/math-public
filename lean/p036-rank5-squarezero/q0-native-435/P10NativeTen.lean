import P10NativeTenLocal
/-! Standalone Lean 4.35 candidate, adapted only from the existing uncompiled generic P10 proof. No prior RankFive objects, all dependencies explicit. Independent mathematical layer only; actual original word guards are not proven here. -/
noncomputable section
namespace RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentPairAnnihilator RankFiveQ1IdempotentResonance
open Polynomial
open scoped BigOperators
variable {K V W:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup W][Module K W]
local notation "E" => Module.End K W

set_option maxHeartbeats 1500000 in
theorem pairBlocks_ann10(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)
    (hOp:∀u:K,opValue T A ε (c2+ε) (c1+ε*(c2+ε)) u=0):
    aeval (pairBlocks A T (2*ε) v w) (plenaryP10 (2*ε) ε c2 c1 c0)=0:=by
  let q:=2*ε
  let L:=pairBlocks A T q v w
  let S0:=scaledThree 2 (c2+ε) (c1+ε*(c2+ε))
  let S1:=scaledThree (2*q) (c2+ε) (c1+ε*(c2+ε))
  let R0:=quartic 2 c2 c1 c0
  let R1:=quartic (2*q) c2 c1 c0
  let R2:=quartic (2*q^2) c2 c1 c0
  let P:=plenaryP10 q ε c2 c1 c0
  have h01:=adjacent_ann A T v w ε c2 c1 c0 hr hTwo hThree hq0 hq1 ht hv hOp 0
  have h12:=adjacent_ann A T v w ε c2 c1 c0 hr hTwo hThree hq0 hq1 ht hv hOp 1
  simp only [Nat.zero_add,pow_zero,pow_one,mul_one] at h01 h12
  have h0:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv 0
  have h2:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv 2
  simp only [pow_zero,mul_one] at h0
  have hA0:aeval (leftPairBlocks A T q v w) ((S0*R1)*R2)=0:=by
    apply upper_ann
    · simpa only [q,S0,R1] using h01
    · exact h2
  have hA:aeval L ((S0*R1)*R2)=0:=by
    apply LinearMap.ext
    intro x
    apply assocPair_inj
    rw [LinearMap.zero_apply,map_zero]
    have he:=intertwine_poly (assocPair (K:=K) (W:=W)) L (leftPairBlocks A T q v w)
      (fun z=>assocPair_intertwine A T q v w z) ((S0*R1)*R2) x
    rw [he,hA0,LinearMap.zero_apply]
  have hB:aeval L (R0*(S1*R2))=0:=by
    apply upper_ann
    · exact h0
    · simpa only [q,S1,R2] using h12
  have hRA:R0=S0*(X-C q):=by
    change quartic 2 c2 c1 c0=S0*(X-C q)
    rw [quartic_factor 2 ε c2 c1 c0 hr] <;> rfl
  have hRB:R1=S1*(X-C (q^2)):=by
    change quartic (2*q) c2 c1 c0=S1*(X-C (q^2))
    rw [quartic_factor (2*q) ε c2 c1 c0 hr]
    have hh:(2*q)*ε=q^2:=by simp [q];ring
    rw [hh] <;> rfl
  have hP:P=S0*S1*R2:=rfl
  have hAeq:(S0*R1)*R2=(X-C (q^2))*P:=by
    rw [hRB,hP];ring
  have hBeq:R0*(S1*R2)=(X-C q)*P:=by
    rw [hRA,hP];ring
  rw [hAeq] at hA
  rw [hBeq] at hB
  have hDiff:aeval L (C (q-q^2)*P)=0:=by
    have he:C (q-q^2)*P=(X-C (q^2))*P-(X-C q)*P:=by
      simp [map_sub] <;> ring
    rw [he,map_sub,hA,hB,sub_zero]
  have hscale:(q-q^2) • aeval L P=0:=by
    rw [map_mul,Polynomial.aeval_C,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at hDiff
    exact hDiff
  have hne:q-q^2≠0:=by
    have he:q-q^2=q*(1-q):=by ring
    rw [he];exact mul_ne_zero hq0 (sub_ne_zero.mpr (Ne.symm hq1))
  exact (smul_eq_zero.mp hscale).resolve_left hne

/-- Reuse exactly the original feature operator, not a new model. -/
theorem feature_ann10(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)
    (hOp:∀u:K,opValue T A ε (c2+ε) (c1+ε*(c2+ε)) u=0):
    aeval (action A ((2:K) • T) (2*ε) v w) (plenaryP10 (2*ε) ε c2 c1 c0)=0:=by
  have hh:=pairBlocks_ann10 A T v w ε c2 c1 c0 hr hTwo hThree hq0 hq1 ht hv hOp
  apply LinearMap.ext
  intro x
  apply regroupPair_injective
  rw [LinearMap.zero_apply,map_zero]
  have he:=intertwine_poly (regroupPair (K:=K) (W:=W)) (action A ((2:K) • T) (2*ε) v w)
    (pairBlocks A T (2*ε) v w) (fun z=>regroupPair_intertwine A T (2*ε) v w z)
    (plenaryP10 (2*ε) ε c2 c1 c0) x
  rw [he,hh,LinearMap.zero_apply]

theorem scaledThree_monic_degree(a p1 p0:K):
    (scaledThree a p1 p0).Monic ∧ (scaledThree a p1 p0).natDegree=3:=by
  have h:scaledThree a p1 p0=
      X^3+C (a*p1-a/2)*X^2+C (a^2*p0-(a/2)*(a*p1))*X+C (-(a/2)*(a^2*p0)):=by
    simp [scaledThree,map_add,map_sub,map_mul,map_neg] <;> ring
  rw [h]
  exact scaled_cubic_monic_degree _ _ _

theorem explicit_monic10(q ε c2 c1 c0:K)(hTwo:(2:K)≠0):
    let P:=plenaryP10 q ε c2 c1 c0
    P.Monic ∧ P.natDegree=10 ∧ P.eval 1=0:=by
  obtain ⟨h0,d0⟩:=scaledThree_monic_degree (2:K) (c2+ε) (c1+ε*(c2+ε))
  obtain ⟨h1,d1⟩:=scaledThree_monic_degree (2*q) (c2+ε) (c1+ε*(c2+ε))
  obtain ⟨h2,d2⟩:=quartic_monic_degree (2*q^2) c2 c1 c0
  refine ⟨(h0.mul h1).mul h2,?_,?_⟩
  · rw [plenaryP10,(h0.mul h1).natDegree_mul h2,h0.natDegree_mul h1,d0,d1,d2]
  · simp [plenaryP10,scaledThree,eval_mul,div_self hTwo]

#print axioms upper_shared
#print axioms adjacent_ann
#print axioms pairBlocks_ann10
#print axioms feature_ann10
#print axioms explicit_monic10
end RankFiveQ1IdempotentTenAnnihilator
