import RankFiveQ1DistinctExceptional

noncomputable section
namespace RankFiveQ1DistinctSeedBranches
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1GeneralizedProjection RankFiveQ1GeneralizedRestrictedPair
open RankFiveQ1FullBlocks RankFiveQ1DistinctSeedAlgebra RankFiveQ1DistinctExceptional
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem seed_branches [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)(ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (v w:W)(hJp:T.P (T.J w)= -T.P (A (T.P v)))
    (hJq:T.Q (T.J w)= -T.Q (A (T.Q v)))
    (hw:A (A (A w))=0)
    (hy3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s))
      (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0):
    ∀j k:Bool, A (A ((if j then T.P else T.Q) (A ((if k then T.P else T.Q) w))))=0 := by
  let P:=T.P
  let Q:=T.Q
  have hsum(x:W):P x+Q x=x:=congrArg (fun f:E=>f x) T.sum
  have hd: A (A (P (A (P w))))=0 ∧ A (A (Q (A (Q w))))=0:=by
    by_cases hc:r+s-1=0
    · apply seed_diagonal A B r s hrs T hF v w hJp hJq <;> rw [hc,zero_smul]
    · obtain ⟨hp,hq⟩:=nonzero_sum_projectors A B ε r s hrs T hF hA v w hJp hJq hw hy3 hc
      exact seed_diagonal A B r s hrs T hF v w hJp hJq (by rw [hp,smul_zero]) (by rw [hq,smul_zero])
  have ht:A (A (P (A (Q w))))+A (A (Q (A (P w))))=0:=by
    have h:=hw
    have h1:A (A (A (P w)))=A (A (P (A (P w))))+A (A (Q (A (P w)))):=by rw [←map_add,←map_add,hsum]
    have h2:A (A (A (Q w)))=A (A (P (A (Q w))))+A (A (Q (A (Q w)))):=by rw [←map_add,←map_add,hsum]
    have h3:A (A (A w))=A (A (A (P w)))+A (A (A (Q w))):=by rw [←map_add,←map_add,←map_add,hsum]
    rw [h3,h1,h2,hd.1,hd.2,zero_add,add_zero] at h
    simpa [add_comm] using h
  have hoff:A (A (P (A (Q w))))=0 ∧ A (A (Q (A (P w))))=0:=by
    by_cases hc:r+s-1=0
    · let S:=K0 B r s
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
      have hr2:2*r-1≠0:=by
        intro h
        apply hrs
        linear_combination h-hc
      have hs2:2*s-1≠0:=by
        intro h
        apply hrs
        linear_combination hc-h
      by_cases hr:r=ε
      · have hs:s-ε≠0:=sub_ne_zero.mpr (fun h=>hrs (hr.trans h.symm))
        let T1:Pair Bs s r:=⟨T0.Q,T0.P,fun x=>by rw [add_comm,T0.sum],fun x=>by rw [add_comm,T0.split],
          T0.QQ,T0.QP,T0.PQ,T0.PP,T0.BQ,T0.BP,T0.QB,T0.PB⟩
        have hsP':∀x,quad Bs (-(s+r)) (s*r) x=0:=by simpa [add_comm s r,mul_comm s r] using hsP
        have hsa':Affine As Bs 1 ε (-(s+r)) (s*r):=by simpa [add_comm s r,mul_comm s r] using hsa
        have hh:=nonzero_root_square As Bs ε s r hrs.symm (by simpa [add_comm] using hc) T1 hsP' hsa' hsA (mul_ne_zero hs hs2)
          ⟨A (P w),hF.intoKernel _⟩
        have hQ0:A (A (Q (A (P w))))=0:=congrArg Subtype.val hh
        rw [hQ0,add_zero] at ht
        exact ⟨ht,hQ0⟩
      · have hh:=nonzero_root_square As Bs ε r s hrs hc T0 hsP hsa hsA (mul_ne_zero (sub_ne_zero.mpr hr) hr2)
          ⟨A (Q w),hF.intoKernel _⟩
        have hP0:A (A (P (A (Q w))))=0:=congrArg Subtype.val hh
        rw [hP0,zero_add] at ht
        exact ⟨hP0,ht⟩
    · obtain ⟨hp,hq⟩:=nonzero_sum_projectors A B ε r s hrs T hF hA v w hJp hJq hw hy3 hc
      have h1:A (A (P (A (P w))))+A (A (Q (A (P w))))=0:=by rw [←map_add,←map_add,hsum,hp]
      have h2:A (A (P (A (Q w))))+A (A (Q (A (Q w))))=0:=by rw [←map_add,←map_add,hsum,hq]
      rw [hd.1,zero_add] at h1
      rw [hd.2,add_zero] at h2
      exact ⟨h2,h1⟩
  intro j k
  cases j <;> cases k
  · exact hd.2
  · exact hoff.2
  · exact hoff.1
  · exact hd.1

#print axioms seed_branches
end RankFiveQ1DistinctSeedBranches
