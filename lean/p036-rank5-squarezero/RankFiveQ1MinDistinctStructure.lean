import RankFiveQ1DistinctTail
import RankFiveQ1MinWordClosure
import RankFiveQ1MinProbe

noncomputable section
namespace RankFiveQ1MinDistinctStructure
open RankFiveQ1GeneralizedProjection RankFiveQ1DistinctNilPart RankFiveQ1FullBlocks
open RankFiveQ1MinWordClosure RankFiveQ1MinProbe RankFiveQ1GeneralizedRestrictedPair
open RankFiveQ1RestrictedAlternating RankFiveInvariantTransfer RankFiveAffineRelation
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem line_image (A B L:E)(r:K)(v w:W)(gen:Gen A B v w)
    (ha:L*A=0)(hb:L*B=r • L)(hv:L v=0):
    ∀x:W,L x∈Submodule.span K {L w}:=by
  let S:Submodule K W:=(Submodule.span K {L w}).comap L
  have hs:Stable A B S:=by
    constructor
    · intro x hx
      change L (A x)∈Submodule.span K {L w}
      rw [show L (A x)=0 from congrArg (fun T:E=>T x) ha]
      exact Submodule.zero_mem _
    · intro x hx
      change L (B x)∈Submodule.span K {L w}
      rw [show L (B x)=r • L x from congrArg (fun T:E=>T x) hb]
      exact Submodule.smul_mem _ _ hx
  have hvS:v∈S:=by change L v∈Submodule.span K {L w};rw [hv];exact Submodule.zero_mem _
  have hwS:w∈S:=Submodule.mem_span_singleton_self _
  have ht:=gen S hs hvS hwS
  intro x
  have hx:x∈S:=by rw [ht];exact Submodule.mem_top
  exact hx

theorem projected_nil_lines (A B:E)(r s:K)(T:Projections B r s)(v w:W)
    (gen:Gen A B v w)(hJA:T.J*A=0)(hJJ:T.J*T.J=0)(hv:T.J v=0):
    (∀x,T.P (T.J x)∈Submodule.span K {T.P (T.J w)})∧
    (∀x,T.Q (T.J x)∈Submodule.span K {T.Q (T.J w)}) := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  have hP:(P*J)*B=r • (P*J):=by
    rw [T.split]
    calc
      _=r • (P*P*J)+s • (P*Q*J)+P*(J*J):=by rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm]; simp only [mul_assoc]; rw [T.JP,T.JQ] <;> noncomm_ring
      _=_:=by rw [T.PP,T.PQ,hJJ,zero_mul,mul_zero,smul_zero,add_zero,add_zero]
  have hQ:(Q*J)*B=s • (Q*J):=by
    rw [T.split]
    calc
      _=r • (Q*P*J)+s • (Q*Q*J)+Q*(J*J):=by rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm]; simp only [mul_assoc]; rw [T.JP,T.JQ] <;> noncomm_ring
      _=_:=by rw [T.QP,T.QQ,hJJ,zero_mul,mul_zero,smul_zero,zero_add,add_zero]
  constructor
  · exact line_image A B (P*J) r v w gen (by rw [mul_assoc,hJA,mul_zero]) hP (by change P (J v)=0;rw [hv,map_zero])
  · exact line_image A B (Q*J) s v w gen (by rw [mul_assoc,hJA,mul_zero]) hQ (by change Q (J v)=0;rw [hv,map_zero])

/-- Low-dimensional contradiction if both actual generalized roots
have nonzero nil parts: six independent vectors via triangular probes. -/
theorem two_nonzero_nil_parts [FiniteDimensional K W](A B:E)(r s:K)(T:Projections B r s)
    (v w:W)(hjv:T.J v=0)(hJJ:T.J*T.J=0)
    (hp:T.P (T.J w)=-T.P (A (T.P v)))
    (hq:T.Q (T.J w)=-T.Q (A (T.Q v)))
    (hx:T.P (A (T.P (T.J w)))=0)(hy:T.Q (A (T.Q (T.J w)))=0)
    (hnp:T.P (T.J w)≠0)(hnq:T.Q (T.J w)≠0):6≤Module.finrank K W:=by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  have pp(x:W):P (P x)=P x:=congrArg (fun f:E=>f x) T.PP
  have qq(x:W):Q (Q x)=Q x:=congrArg (fun f:E=>f x) T.QQ
  have pq(x:W):P (Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have qp(x:W):Q (P x)=0:=congrArg (fun f:E=>f x) T.QP
  have jp(x:W):J (P x)=P (J x):=congrArg (fun f:E=>f x) T.JP
  have jq(x:W):J (Q x)=Q (J x):=congrArg (fun f:E=>f x) T.JQ
  have jj(x:W):J (J x)=0:=congrArg (fun f:E=>f x) hJJ
  let vec:Fin 6→W:=![P w,Q w,P v,Q v,P (J w),Q (J w)]
  let probes:Fin 6→W→ₗ[K]W:=![P*J,Q*J,P*A*P,Q*A*Q,P,Q]
  apply dimension vec probes
  · intro i;fin_cases i
    · change P (J (P w))≠0;rw [jp,pp];exact hnp
    · change Q (J (Q w))≠0;rw [jq,qq];exact hnq
    · change P (A (P (P v)))≠0;rw [pp];intro h;rw [h,neg_zero] at hp;exact hnp hp
    · change Q (A (Q (Q v)))≠0;rw [qq];intro h;rw [h,neg_zero] at hq;exact hnq hq
    · change P (P (J w))≠0;rw [pp];exact hnp
    · change Q (Q (J w))≠0;rw [qq];exact hnq
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals first | (change P (J (Q w))=0;rw[jq,pq]) | (change P (J (P v))=0;rw[jp,pp,hjv,map_zero]) | (change P (J (Q v))=0;rw[jq,pq]) |
      (change P (J (P (J w)))=0;rw[jp,jj,map_zero,map_zero]) | (change P (J (Q (J w)))=0;rw[jq,jj,map_zero,map_zero]) |
      (change Q (J (P v))=0;rw[jp,qp]) | (change Q (J (Q v))=0;rw[jq,qq,hjv,map_zero]) |
      (change Q (J (P (J w)))=0;rw[jp,jj,map_zero,map_zero]) | (change Q (J (Q (J w)))=0;rw[jq,jj,map_zero,map_zero]) |
      (change P (A (P (Q v)))=0;rw[pq,map_zero,map_zero]) | (change P (A (P (P (J w)))) = 0;rw [pp];exact hx) |
      (change P (A (P (Q (J w))))=0;rw[pq,map_zero,map_zero]) |
      (change Q (A (Q (P (J w))))=0;rw[qp,map_zero,map_zero]) | (change Q (A (Q (Q (J w)))) = 0;rw [qq];exact hy) |
      (change P (Q (J w))=0;exact pq _)

/-- Recover the needed diagonal-square property directly from the
already accepted K0 restricted affine coefficient theorem. -/
theorem diagonal_square_kernel [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)(ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A):
    (∀x,T.J x=0→T.P (A (T.P (A (T.P x))))=0)∧
    (∀x,T.J x=0→T.Q (A (T.Q (A (T.Q x))))=0):=by
  let S:=K0 B r s
  have hSA:∀x∈S,A x∈S:=fun x _=>hF.intoKernel x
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
  obtain ⟨hX,hY,_,_⟩:=restricted_alternating As Bs ε r s hrs T0 hsP hsa hsA
  constructor
  · intro x hx
    let z:S:=⟨x,(T.kernel x).mp hx⟩
    have hh:=congrArg (fun f:Module.End K S=>f (T0.P z)) hX
    exact congrArg Subtype.val hh
  · intro x hx
    let z:S:=⟨x,(T.kernel x).mp hx⟩
    have hh:=congrArg (fun f:Module.End K S=>f (T0.Q z)) hY
    exact congrArg Subtype.val hh

#print axioms line_image
#print axioms projected_nil_lines
#print axioms two_nonzero_nil_parts
#print axioms diagonal_square_kernel
end RankFiveQ1MinDistinctStructure