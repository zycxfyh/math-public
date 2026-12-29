import RankFiveQ1FullBlocks
import RankFiveQ1ThreeContinuation
import RankFiveQ1WordRuns

noncomputable section
namespace RankFiveQ1DistinctGlobalWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DistinctProjection
open RankFiveQ1GeneralizedProjection RankFiveQ1GeneralizedRestrictedPair
open RankFiveQ1FullBlocks RankFiveQ1RestrictedAlternating RankFiveQ1ThreeContinuation
open RankFiveQ1WordRuns RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem full_four_gate [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (hTwo:(2:K)≠0):
    ∀i j k:Bool,A*(if i then T.P else T.Q)*A*(if j then T.P else T.Q)*A*(if k then T.P else T.Q)*A=0 := by
  have h:=full_blocks A B ε r s hrs hTwo T ha hA hP2
  let S:=K0 B r s
  have hSA:∀x∈S,A x∈S:=fun x _=>h.intoKernel x
  let As:=A.restrict hSA
  let Bs:=B.restrict (stableB B r s)
  let T0:=restrictedPair B r s T
  have hS:Stable A B S:=⟨hSA,stableB B r s⟩
  have hsa:Affine As Bs 1 ε (-(r+s)) (r*s):=restrict_affine A B S hS 1 ε (-(r+s)) (r*s) ha
  have hsA:FourZero As:=restrict_four_zero A B S hS hA
  have hsP(z:S):quad Bs (-(r+s)) (r*s) z=0:=by
    apply Subtype.val_injective
    change (quad Bs (-(r+s)) (r*s) z).1=0
    have hz:quad B (-(r+s)) (r*s) z.1=0:=z.2
    rw [quad_apply] at hz
    simpa [quad_apply,Bs,LinearMap.restrict_apply] using hz
  obtain ⟨_,_,hAP,hAQ⟩:=restricted_alternating As Bs ε r s hrs T0 hsP hsa hsA
  let P:=T0.P
  let Q:=T0.Q
  let U:=P*As*Q
  let V:=Q*As*P
  have hpq:P+Q=1:=by apply LinearMap.ext; intro x; exact T0.sum x
  have hUU:U*U=0:=by apply LinearMap.ext; intro x; change P (As (Q (P (As (Q x)))))=0; rw [T0.QP,map_zero,map_zero]
  have hVV:V*V=0:=by apply LinearMap.ext; intro x; change Q (As (P (Q (As (P x)))))=0; rw [T0.PQ,map_zero,map_zero]
  have hPV:P*V=0:=by apply LinearMap.ext; intro x; change P (Q (As (P x)))=0; exact T0.PQ _
  have hPU:P*U=U:=by apply LinearMap.ext; intro x; change P (P (As (Q x)))=P (As (Q x)); exact T0.PP _
  intro i j k
  ext x
  let ax:S:=⟨A x,h.intoKernel x⟩
  let z:S:=(if k then P else Q) ax
  have hz:As (As (As z))=0:=by
    apply Subtype.val_injective
    cases k
    · exact congrArg (fun f:E=>f x) h.tripleQ
    · exact congrArg (fun f:E=>f x) h.tripleP
  have hg:=congrArg Subtype.val (three_gate As P Q U V hpq hAP hAQ hVV hUU hPV hPU z hz i j)
  cases i <;> cases j <;> cases k <;> exact hg

theorem pow_on_kernel (B:E)(r s:K)(T:Projections B r s)(n:ℕ)(y:W)
    (hy:y∈K0 B r s):(B^n) y=r^n • T.P y+s^n • T.Q y:=by
  let z:K0 B r s:=⟨y,hy⟩
  let Bs:=B.restrict (stableB B r s)
  let T0:=restrictedPair B r s T
  have he (i:ℕ):((Bs^i) z).1=(B^i) y:=by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      change B (((Bs^i) z).1)=_
      rw [ih]
  have hh:=congrArg Subtype.val (pair_pow Bs r s T0 n z)
  rw [he] at hh
  exact hh

theorem distinct_full_four_words [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (l:List Bool)(hl:4≤l.count true):word A B l=0:=by
  obtain ⟨T⟩:=construct B r s hrs hP2
  have h:=full_blocks A B ε r s hrs hTwo T ha hA hP2
  have gate:=full_four_gate A B ε r s hrs T ha hA hP2 hTwo
  apply four_run_zero A B _ l hl
  intro i j k
  ext x
  have hpow (n:ℕ)(v:W):(B^n) (A v)=r^n • T.P (A v)+s^n • T.Q (A v):=
    pow_on_kernel B r s T n (A v) (h.intoKernel v)
  have g(a b c:Bool):A ((if a then T.P else T.Q) (A ((if b then T.P else T.Q) (A ((if c then T.P else T.Q) (A x))))))=0:=
    congrArg (fun f:E=>f x) (gate a b c)
  have gPPP:A (T.P (A (T.P (A (T.P (A x))))))=0:=g true true true
  have gPPQ:A (T.P (A (T.P (A (T.Q (A x))))))=0:=g true true false
  have gPQP:A (T.P (A (T.Q (A (T.P (A x))))))=0:=g true false true
  have gPQQ:A (T.P (A (T.Q (A (T.Q (A x))))))=0:=g true false false
  have gQPP:A (T.Q (A (T.P (A (T.P (A x))))))=0:=g false true true
  have gQPQ:A (T.Q (A (T.P (A (T.Q (A x))))))=0:=g false true false
  have gQQP:A (T.Q (A (T.Q (A (T.P (A x))))))=0:=g false false true
  have gQQQ:A (T.Q (A (T.Q (A (T.Q (A x))))))=0:=g false false false
  change A ((B^i) (A ((B^j) (A ((B^k) (A x))))))=0
  simp only [hpow,map_add,map_smul]
  simp [gPPP,gPPQ,gPQP,gPQQ,gQPP,gQPQ,gQQP,gQQQ]

#print axioms full_four_gate
#print axioms pow_on_kernel
#print axioms distinct_full_four_words
end RankFiveQ1DistinctGlobalWords
