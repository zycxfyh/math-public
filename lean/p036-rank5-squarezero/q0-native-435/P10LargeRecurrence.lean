import P10LargeCases
import P10NativeTenLocal
import P10NativeTen
import P10NativeCore
import P10NativeConditionalOriginal

/-! New characteristic-independent wrappers: use arbitrary five-point interpolation and exact prior algebraic proof declarations. Original accepted sources/objects remain unchanged. -/
noncomputable section
set_option maxHeartbeats 1500000

namespace RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentPairAnnihilator RankFiveQ1IdempotentResonance
open Polynomial
open scoped BigOperators
variable {K V W:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem adjacent_ann_five(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)
    (hOp:∀u:K,opValue T A ε (c2+ε) (c1+ε*(c2+ε)) u=0)(j:ℕ):
    let q:=2*ε
    aeval (upper (pairBlock T v q j) (pairBlock T v q (j+1))
      (connect A (q^j) w))
      (scaledThree (2*q^j) (c2+ε) (c1+ε*(c2+ε))*
       quartic (2*q^(j+1)) c2 c1 c0)=0:=by
  let q:=2*ε
  let a:=2*q^j
  let a':=2*q^(j+1)
  let lam:=q^(j+1)
  let S:=scaledThree a (c2+ε) (c1+ε*(c2+ε))
  let H:=leftQuot a' ε (c2+ε) (c1+ε*(c2+ε))
  have hlam: a*ε=lam:=by simp [a,lam,q,pow_succ] <;> ring
  have hlam':a'/2=lam:=by simp [a',lam] <;> field_simp [hTwo]
  have hM:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv j
  have hN:=pairBlock_ann T v ε c2 c1 c0 hr hTwo ht hv (j+1)
  have hRM:quartic a c2 c1 c0=S*(X-C lam):=by
    rw [quartic_factor a ε c2 c1 c0 hr,hlam]
  have hRN:quartic a' c2 c1 c0=(X-C lam)*H:=by
    rw [left_factor a' ε c2 c1 c0 hr,hlam']
  change aeval (upper (pairBlock T v q j) (pairBlock T v q (j+1))
    (connect A (q^j) w)) (S*quartic a' c2 c1 c0)=0
  rw [hRN]
  apply upper_shared
  · rw [←hRM];exact hM
  · rw [←hRN];exact hN
  · rintro ⟨s,y⟩ hEig
    have h1:=congrArg Prod.fst hEig
    have h2:=congrArg Prod.snd hEig
    have hqpow:lam≠0:=pow_ne_zero _ hq0
    have hs:s=0:=by
      have h3:lam*(q-1)*s=0:=by
        change q^(j+1+1)*s=lam*s at h1
        rw [pow_succ] at h1
        change lam*q*s=lam*s at h1
        linear_combination h1
      have hn:lam*(q-1)≠0:=mul_ne_zero hqpow (sub_ne_zero.mpr hq1)
      exact (mul_eq_zero.mp h3).resolve_left hn
    subst s
    have hy0:lam • ((2:K) • T y-y)=0:=by
      simp [pairBlock,pairOp,lower,scalarFeed,LinearMap.smul_apply,smul_sub,smul_smul,lam,q] at h2 ⊢
      linear_combination (norm:=module) h2
    have h2y: (2:K) • T y-y=0:=(smul_eq_zero.mp hy0).resolve_left hqpow
    have hhalf:(1/2:K)*2=1:=by field_simp [hTwo]
    have hy:T y=(1/2:K) • y:=by
      have hh:=congrArg (fun z:W=>(1/2:K) • z) h2y
      simp only [smul_sub,smul_smul,hhalf,one_smul,smul_zero,sub_eq_zero] at hh
      exact hh
    have hvA:=resonant_A_five T A ε (c2+ε) (c1+ε*(c2+ε)) hTwo hFive hOp y hy
    have hScaled:aeval (a • T) S (A y)=0:=
      scaled_source T (A y) a (c2+ε) (c1+ε*(c2+ε)) hTwo hvA
    let I:=LinearMap.inr K K W
    have hI(z:W):I ((a • T) z)=(pairBlock T v q j) (I z):=by
      apply Prod.ext <;> simp [a,I,pairBlock,pairOp,lower,scalarFeed,scalarEnd]
    have hC:connect A (q^j) w (0,y)=I (a • A y):=by
      apply Prod.ext <;> simp [a,I,connect]
    rw [hC,←intertwine_poly I _ _ hI S,map_smul,hScaled,smul_zero,map_zero]
#print axioms adjacent_ann_five
end RankFiveQ1IdempotentTenAnnihilator

namespace RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentPairAnnihilator RankFiveQ1IdempotentResonance
open Polynomial
open scoped BigOperators
variable {K V W:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem pairBlocks_ann10_five(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hq0:2*ε≠0)(hq1:2*ε≠1)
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
  have h01:=adjacent_ann_five A T v w ε c2 c1 c0 hr hTwo hFive hq0 hq1 ht hv hOp 0
  have h12:=adjacent_ann_five A T v w ε c2 c1 c0 hr hTwo hFive hq0 hq1 ht hv hOp 1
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
#print axioms pairBlocks_ann10_five
end RankFiveQ1IdempotentTenAnnihilator

namespace RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1FeatureAnnihilator RankFiveQ1FeatureLift
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentPairAnnihilator RankFiveQ1IdempotentResonance
open Polynomial
open scoped BigOperators
variable {K V W:Type*}[Field K][AddCommGroup V][Module K V]
  [AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem feature_ann10_five(A T:E)(v w:W)(ε c2 c1 c0:K)
    (hr:ε^3+c2*ε^2+c1*ε+c0=0)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hq0:2*ε≠0)(hq1:2*ε≠1)
    (ht:(T^3+c2 • T^2+c1 • T+c0 • (1:E))*(T-(1/2:K) • 1)=0)
    (hv:quad T (c2+ε) (c1+ε*(c2+ε)) ((2:K) • T v-v)=0)
    (hOp:∀u:K,opValue T A ε (c2+ε) (c1+ε*(c2+ε)) u=0):
    aeval (action A ((2:K) • T) (2*ε) v w) (plenaryP10 (2*ε) ε c2 c1 c0)=0:=by
  have hh:=pairBlocks_ann10_five A T v w ε c2 c1 c0 hr hTwo hFive hq0 hq1 ht hv hOp
  apply LinearMap.ext
  intro x
  apply regroupPair_injective
  rw [LinearMap.zero_apply,map_zero]
  have he:=intertwine_poly (regroupPair (K:=K) (W:=W)) (action A ((2:K) • T) (2*ε) v w)
    (pairBlocks A T (2*ε) v w) (fun z=>regroupPair_intertwine A T (2*ε) v w z)
    (plenaryP10 (2*ε) ε c2 c1 c0) x
  rw [he,hh,LinearMap.zero_apply]
#print axioms feature_ann10_five
end RankFiveQ1IdempotentTenAnnihilator

namespace P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1FeatureAnnihilator
open RankFiveQ1IdempotentSpectrumTail RankFiveQ1IdempotentSourceQuartic
open RankFiveQ1IdempotentResonance RankFiveQ1IdempotentTenAnnihilator Polynomial
open scoped BigOperators
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem projected_recurrence10_five(A B:E)(β ε c2 c1 c0:K)(v w:W)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hq0:2*ε≠0)(hq1:2*ε≠1)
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
  have hv:=constant_source_five T A ε (c2+ε) (c1+ε*(c2+ε)) v w h3 hTwo hFive hSource
  have hA:=feature_ann10_five A T v w ε c2 c1 c0 hr hTwo hFive hq0 hq1 hTail hv hOp
  intro u
  exact recurrence A B ((2:K) • T) (2*ε) v w
    (shifted_C_stable A B β) hop hw P hA u
#print axioms projected_recurrence10_five
end P10NativeCore

namespace P10NativeConditionalOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance Polynomial
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]
variable {m:Mul K V}{N p:V}{S:Submodule K V}

theorem original_nonzero10_given_words_five(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)(hq0:2*c.ε≠0)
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
  have hGen:=projected_recurrence10_five c.A c.T 0 c.ε c2 c1 c0 c.v c.w hTwo hFive hq0 hq1 hr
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
#print axioms original_nonzero10_given_words_five
end P10NativeConditionalOriginal

namespace P10NativeConditionalOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance Polynomial
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]
variable {m:Mul K V}{N p:V}{S:Submodule K V}

theorem original10_given_words_five(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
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
  · obtain ⟨P,hm,hd,hRec⟩:=original_nonzero10_given_words_five ω E h hp hpp c hTwo hFive hq hop hw
    refine ⟨P.coeff,?_⟩
    intro x hx
    have hh:=hRec x hx
    have hc:P.coeff P.natDegree=1:=hm
    rw [Finset.sum_range_succ,hc,one_smul,hd,add_comm] at hh
    exact hh
#print axioms original10_given_words_five
end P10NativeConditionalOriginal

namespace P10NativeConditionalOriginal
open Q0Native P10NativeChart P10NativeTrainBridge P10NativeCore
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift RankFiveQ1IdempotentTenAnnihilator
open RankFiveQ1IdempotentSourceQuartic RankFiveQ1IdempotentResonance Polynomial
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]
variable {m:Mul K V}{N p:V}{S:Submodule K V}

theorem original10_given_original_words_five(ω:V→ₗ[K]K)(E:V)(h:Conditions m ω E N S)
    (hp:ω p=1)(hpp:m p p=p)(c:Chart m N p S)
    (hTwo:(2:K)≠0)(hFive:P10LargeField.FivePoints K)
    (hop:∀l:List Bool,3≤l.count true→word c.A (endOn m S E h.eStable) l=0)
    (hw:Nil c.A (endOn m S E h.eStable) 2 c.w):
    PlenaryAt m ω 10:=by
  obtain ⟨β,hβ⟩:=recenter_actions ω E h hp c
  apply original10_given_words_five ω E h hp hpp c hTwo hFive
  · rw [hβ]
    exact word_guard_shift c.A (endOn m S E h.eStable) β hop
  · rw [hβ]
    exact nil_shift c.A (endOn m S E h.eStable) β 2 c.w hw
#print axioms original10_given_original_words_five
end P10NativeConditionalOriginal
