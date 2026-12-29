import RankFiveQ1DistinctSeedBranches

noncomputable section
namespace RankFiveQ1DistinctSeedWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1GeneralizedProjection RankFiveQ1GeneralizedRestrictedPair
open RankFiveQ1FullBlocks RankFiveQ1DistinctGlobalWords RankFiveQ1DistinctNilPart
open RankFiveQ1DistinctSeedBranches RankFiveQ1DistinctTail RankFiveQ1RestrictedAlternating
open RankFiveQ1DoubleWord RankFiveQ1WordRuns
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem two_gate (A P Q U V:E)(hs:P+Q=1)
    (hp:A*P*A=V*A)(hq:A*Q*A=U*A)(hPV:P*V=0)(hPU:P*U=U)
    (x:W)(hx:A (A x)=0):
    ∀i:Bool,A ((if i then P else Q) (A x))=0 := by
  have hsum:A*A=V*A+U*A:=by
    calc
      _=A*(P+Q)*A:=by simp [hs]
      _=A*P*A+A*Q*A:=by noncomm_ring
      _=_:=by rw [hp,hq]
  have hh:(V*A) x+(U*A) x=0:=by
    have h:=congrArg (fun f:E=>f x) hsum
    change A (A x)=(V*A) x+(U*A) x at h
    rw [hx] at h; exact h.symm
  have he:P*(V*A+U*A)=U*A:=by
    calc
      _=(P*V)*A+(P*U)*A:=by noncomm_ring
      _=_:=by rw [hPV,hPU,zero_mul,zero_add]
  have hu:(U*A) x=0:=by
    have h:=congrArg P hh
    change (P*(V*A+U*A)) x=P 0 at h
    rw [he,map_zero] at h; exact h
  rw [hu,add_zero] at hh
  intro i
  cases i
  · exact (congrArg (fun f:E=>f x) hq).trans hu
  · exact (congrArg (fun f:E=>f x) hp).trans hh

theorem seed_gate [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(hv:quad B (-(r+s)) (r*s) v=0)
    (hy1:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0)
    (hy3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s))
      (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0)
    (hw:A (A (A w))=0):
    ∀i j k:Bool,A ((if i then T.P else T.Q) (A ((if j then T.P else T.Q)
      (A ((if k then T.P else T.Q) w)))))=0 := by
  have hF:=full_blocks A B ε r s hrs hTwo T ha hA hP2
  obtain ⟨hJp,hJq⟩:=nil_seed A B r s hrs T hF hP2 v w hv hy1
  have hbranches:=seed_branches A B ε r s hrs T hF ha hA v w hJp hJq hw hy3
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
  obtain ⟨_,_,hAP,hAQ⟩:=restricted_alternating As Bs ε r s hrs T0 hsP hsa hsA
  let P:=T0.P
  let Q:=T0.Q
  let U:=P*As*Q
  let V:=Q*As*P
  have hpq:P+Q=1:=by apply LinearMap.ext; intro x; exact T0.sum x
  have hPV:P*V=0:=by apply LinearMap.ext; intro x; change P (Q (As (P x)))=0; exact T0.PQ _
  have hPU:P*U=U:=by apply LinearMap.ext; intro x; change P (P (As (Q x)))=P (As (Q x)); exact T0.PP _
  intro i j k
  let ax:S:=⟨A ((if k then T.P else T.Q) w),hF.intoKernel _⟩
  let z:S:=(if j then P else Q) ax
  have hz:As (As z)=0:=by
    apply Subtype.val_injective
    cases j <;> cases k
    · exact hbranches false false
    · exact hbranches false true
    · exact hbranches true false
    · exact hbranches true true
  have hg:=congrArg Subtype.val (two_gate As P Q U V hpq hAP hAQ hPV hPU z hz i)
  cases i <;> cases j <;> cases k <;> exact hg

theorem seed_three_runs [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(hv:quad B (-(r+s)) (r*s) v=0)
    (hy1:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0)
    (hy3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s))
      (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0)
    (hw:A (A (A w))=0):
    ∀i j k:ℕ,(A*B^i*A*B^j*A*B^k) w=0 := by
  obtain ⟨T⟩:=construct B r s hrs hP2
  have hF:=full_blocks A B ε r s hrs hTwo T ha hA hP2
  obtain ⟨hJp,hJq⟩:=nil_seed A B r s hrs T hF hP2 v w hv hy1
  have gate:=seed_gate A B ε r s hrs hTwo T ha hA hP2 v w hv hy1 hy3 hw
  have four:=full_four_gate A B ε r s hrs T ha hA hP2 hTwo
  have hpow(n:ℕ)(z:W):(B^n) (A z)=r^n • T.P (A z)+s^n • T.Q (A z):=
    pow_on_kernel B r s T n _ (hF.intoKernel z)
  intro i j k
  obtain ⟨a,b,c,d,hk⟩:=power_split B r s T (nil_part B r s T hP2).1 k
  have hp(u z:Bool): A ((if u then T.P else T.Q) (A ((if z then T.P else T.Q) (A (T.P (T.J w))))))=0:=by
    rw [hJp,map_neg]
    simp only [map_neg]
    have hh:=congrArg (fun f:E=>f (T.P v)) (four u z true)
    change A ((if u then T.P else T.Q) (A ((if z then T.P else T.Q) (A (T.P (A (T.P v)))))))=0 at hh
    rw [hh,neg_zero]
  have hq(u z:Bool): A ((if u then T.P else T.Q) (A ((if z then T.P else T.Q) (A (T.Q (T.J w))))))=0:=by
    rw [hJq,map_neg]
    simp only [map_neg]
    have hh:=congrArg (fun f:E=>f (T.Q v)) (four u z false)
    change A ((if u then T.P else T.Q) (A ((if z then T.P else T.Q) (A (T.Q (A (T.Q v)))))))=0 at hh
    rw [hh,neg_zero]
  have hPPP:=gate true true true
  have hPPQ:=gate true true false
  have hPQP:=gate true false true
  have hPQQ:=gate true false false
  have hQPP:=gate false true true
  have hQPQ:=gate false true false
  have hQQP:=gate false false true
  have hQQQ:=gate false false false
  have hpPP:=hp true true
  have hpPQ:=hp true false
  have hpQP:=hp false true
  have hpQQ:=hp false false
  have hqPP:=hq true true
  have hqPQ:=hq true false
  have hqQP:=hq false true
  have hqQQ:=hq false false
  change A ((B^i) (A ((B^j) (A ((B^k) w)))))=0
  rw [hk]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_smul,hpow]
  simp at hPPP hPPQ hPQP hPQQ hQPP hQPQ hQQP hQQQ hpPP hpPQ hpQP hpQQ hqPP hqPQ hqQP hqQQ
  simp [hPPP,hPPQ,hPQP,hPQQ,hQPP,hQPQ,hQQP,hQQQ,hpPP,hpPQ,hpQP,hpQQ,hqPP,hqPQ,hqQP,hqQQ]

#print axioms two_gate
#print axioms seed_gate
#print axioms seed_three_runs
end RankFiveQ1DistinctSeedWords
