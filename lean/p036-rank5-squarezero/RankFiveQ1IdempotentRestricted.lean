import RankFiveQ1MinDistinctRestricted
import RankFiveQ1MinDistinctGate

noncomputable section
namespace RankFiveQ1IdempotentRestricted
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1GeneralizedProjection
open RankFiveQ1FullBlocks RankFiveQ1GeneralizedRestrictedPair RankFiveQ1SemisimpleCore
open RankFiveQ1RestrictedAlternating RankFiveQ1ThreeContinuation RankFiveQ1DistinctSeedWords
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Genuine semi-simple restricted operator identities lifted to K0, without
claiming the whole generalized root space is semi-simple. -/
structure RestrictedPaths (A B:E)(ε r s:K)(T:Projections B r s):Prop where
  cube:∀x,T.J x=0→A (A (A x))=0
  gate3:∀x,T.J x=0→∀i j:Bool,A ((if i then T.P else T.Q) (A ((if j then T.P else T.Q) (A x))))=0
  gate2:∀x,T.J x=0→A (A x)=0→∀i:Bool,A ((if i then T.P else T.Q) (A x))=0
  nonzeroP:(r-ε)*(2*r-1)≠0→∀x,T.J x=0→A (A (T.P x))=0
  nonzeroQ:(s-ε)*(2*s-1)≠0→∀x,T.J x=0→A (A (T.Q x))=0

theorem restricted_paths [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)(ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A):
    RestrictedPaths A B ε r s T :=by
  let S:=K0 B r s
  have hSA:∀x∈S,A x∈S:=fun x _=>hF.intoKernel x
  let As:=A.restrict hSA
  let Bs:=B.restrict (stableB B r s)
  let T0:=restrictedPair B r s T
  have hS:Stable A B S:=⟨hSA,stableB B r s⟩
  have hsa:Affine As Bs 1 ε (-(r+s)) (r*s):=restrict_affine A B S hS 1 ε (-(r+s)) (r*s) ha
  have hsA:FourZero As:=restrict_four_zero A B S hS hA
  have hsP (z:S):quad Bs (-(r+s)) (r*s) z=0:=by
    apply Subtype.val_injective
    change (quad Bs (-(r+s)) (r*s) z).1=0
    have hz:quad B (-(r+s)) (r*s) z.1=0:=z.2
    rw [quad_apply] at hz
    simpa [quad_apply,Bs,LinearMap.restrict_apply] using hz
  let P:=T0.P
  let Q:=T0.Q
  let U:=P*As*Q
  let V:=Q*As*P
  have H:=core As Bs ε r s hrs T0 hsP hsa hsA
  have cube:=cube_zero As Bs ε r s hrs T0 H
  obtain ⟨_,_,hAP,hAQ⟩:=restricted_alternating As Bs ε r s hrs T0 hsP hsa hsA
  have hpq:P+Q=1:=by apply LinearMap.ext;intro x;exact T0.sum x
  have hUU:U*U=0:=by apply LinearMap.ext;intro x;change P (As (Q (P (As (Q x)))))=0;rw [T0.QP,map_zero,map_zero]
  have hVV:V*V=0:=by apply LinearMap.ext;intro x;change Q (As (P (Q (As (P x)))))=0;rw [T0.PQ,map_zero,map_zero]
  have hPV:P*V=0:=by apply LinearMap.ext;intro x;change P (Q (As (P x)))=0;exact T0.PQ _
  have hPU:P*U=U:=by apply LinearMap.ext;intro x;change P (P (As (Q x)))=P (As (Q x));exact T0.PP _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    exact congrArg Subtype.val (cube ⟨x,(T.kernel x).mp hx⟩)
  · intro x hx i j
    let z:S:=⟨x,(T.kernel x).mp hx⟩
    have h:=congrArg Subtype.val (three_gate As P Q U V hpq hAP hAQ hVV hUU hPV hPU z (cube z) i j)
    cases i <;> cases j <;> exact h
  · intro x hx h2 i
    let z:S:=⟨x,(T.kernel x).mp hx⟩
    have hz:As (As z)=0:=Subtype.val_injective h2
    have h:=congrArg Subtype.val (two_gate As P Q U V hpq hAP hAQ hPV hPU z hz i)
    cases i <;> exact h
  · intro hc x hx
    exact congrArg Subtype.val ((nonzero_root As Bs ε r s hrs T0 H hc).2 ⟨x,(T.kernel x).mp hx⟩)
  · intro hc x hx
    exact congrArg Subtype.val ((nonzero_root As Bs ε s r hrs.symm (swap Bs r s T0) (swap_core As Bs ε r s T0 H) hc).2 ⟨x,(T.kernel x).mp hx⟩)

#print axioms restricted_paths
end RankFiveQ1IdempotentRestricted