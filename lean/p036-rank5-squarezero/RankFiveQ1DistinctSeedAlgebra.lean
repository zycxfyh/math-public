import RankFiveQ1DistinctTail

noncomputable section
namespace RankFiveQ1DistinctSeedAlgebra
open RankFiveAffineRelation RankFiveQ1RestrictedCoefficients RankFiveQ1FullBlocks
open RankFiveQ1GeneralizedProjection RankFiveQ1DistinctTail
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem seed_diagonal (A B:E)(r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)(v w:W)
    (hJp:T.P (T.J w)= -T.P (A (T.P v)))
    (hJq:T.Q (T.J w)= -T.Q (A (T.Q v)))
    (hzero:(r+s-1) • A (A (A (T.P w)))=0)
    (hzero':(r+s-1) • A (A (A (T.Q w)))=0):
    A (A (T.P (A (T.P w))))=0 ∧ A (A (T.Q (A (T.Q w))))=0 := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  let C:=crossLinear A B (-(r+s))
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hp(x:W):P (P x)=P x:=congrArg (fun f:E=>f x) T.PP
  have hq(x:W):Q (Q x)=Q x:=congrArg (fun f:E=>f x) T.QQ
  have hpq(x:W):P (Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have hqp(x:W):Q (P x)=0:=congrArg (fun f:E=>f x) T.QP
  have hjp(x:W):J (P x)=P (J x):=congrArg (fun f:E=>f x) T.JP
  have hjq(x:W):J (Q x)=Q (J x):=congrArg (fun f:E=>f x) T.JQ
  have hjp0:A (A (A (J (P w))))=0:=by
    rw [hjp,hJp,map_neg,map_neg,map_neg]
    have hh:A (A (A (P (A (P v)))))=0:=congrArg (fun f:E=>f (P v)) hF.tripleP
    rw [hh,neg_zero]
  have hjq0:A (A (A (J (Q w))))=0:=by
    rw [hjq,hJq,map_neg,map_neg,map_neg]
    have hh:A (A (A (Q (A (Q v)))))=0:=congrArg (fun f:E=>f (Q v)) hF.tripleQ
    rw [hh,neg_zero]
  have hCA(x:W):A (A (C x))= -((r+s-1) • A (A (A x))):=congrArg (fun f:E=>f x) hF.AAC
  have hCp:C (P w)=(r-s) • P (A (P w))+A (J (P w)):=by
    dsimp only [C]; rw [hF.expansion]
    change (r-s) • (P (A (P (P w)))-Q (A (Q (P w))))+A (J (P w))=_
    rw [hp,hqp,map_zero,map_zero,sub_zero]
  have hCq:C (Q w)= -((r-s) • Q (A (Q w)))+A (J (Q w)):=by
    dsimp only [C]; rw [hF.expansion]
    change (r-s) • (P (A (P (Q w)))-Q (A (Q (Q w))))+A (J (Q w))=_
    rw [hq,hpq,map_zero,map_zero,zero_sub,smul_neg]
  have hP:=hCA (P w)
  rw [hCp,map_add,map_add,map_smul,map_smul,hjp0,add_zero,hzero,neg_zero] at hP
  have hQ:=hCA (Q w)
  rw [hCq,map_add,map_add,map_neg,map_neg,map_smul,map_smul,hjq0,add_zero,hzero',neg_zero,neg_eq_zero] at hQ
  exact ⟨(smul_eq_zero.mp hP).resolve_left hδ,(smul_eq_zero.mp hQ).resolve_left hδ⟩

theorem nonzero_sum_projectors (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (hF:Facts A B r s T)(hA:RankFiveInvariantTransfer.FourZero A)
    (v w:W)(hJp:T.P (T.J w)= -T.P (A (T.P v)))
    (hJq:T.Q (T.J w)= -T.Q (A (T.Q v)))
    (hw:A (A (A w))=0)
    (hy3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s))
      (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0)
    (hc:r+s-1≠0):
    A (A (A (T.P w)))=0 ∧ A (A (A (T.Q w)))=0 := by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  let C:=crossLinear A B (-(r+s))
  have hCA(x:W):A (A (C x))= -((r+s-1) • A (A (A x))):=congrArg (fun f:E=>f x) hF.AAC
  have h0:=congrArg (fun x:W=>A (A x)) hy3
  change A (A (quad B (-(r+s)) (r*s) (A w)+C (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))))=A (A 0) at h0
  rw [hF.intoKernel,map_zero,zero_add,map_add,map_add,hA,map_zero,add_zero,hCA] at h0
  rw [neg_eq_zero] at h0
  have hv0:= (smul_eq_zero.mp h0).resolve_left hc
  have h4v:A (A (A (A v)))=0:=hA v
  simp only [map_add,map_smul,hw,h4v,smul_zero,add_zero] at hv0
  have hsum(x:W):P x+Q x=x:=congrArg (fun f:E=>f x) T.sum
  have hJ:J w=P (J w)+Q (J w):=(hsum _).symm
  have hJW:A (A (A (J w)))=0:=by
    rw [hJ,hJp,hJq]; simp only [map_add,map_neg]
    have hp:A (A (A (P (A (P v)))))=0:=congrArg (fun f:E=>f (P v)) hF.tripleP
    have hq:A (A (A (Q (A (Q v)))))=0:=congrArg (fun f:E=>f (Q v)) hF.tripleQ
    rw [hp,hq,neg_zero,add_zero]
  have hsum3:A (A (A (P w)))+A (A (A (Q w)))=0:=by
    rw [←map_add,←map_add,←map_add,hsum,hw]
  have hBw:B w=r • P w+s • Q w+J w:=congrArg (fun f:E=>f w) T.split
  rw [hBw] at hv0; simp only [map_add,map_smul,hJW,add_zero] at hv0
  have hp0:(r-s) • A (A (A (P w)))=0:=by
    have hq0:A (A (A (Q w)))= -A (A (A (P w))):=eq_neg_of_add_eq_zero_right hsum3
    rw [hq0,smul_neg,←sub_eq_add_neg,←sub_smul] at hv0
    exact hv0
  have hp0':A (A (A (P w)))=0:=(smul_eq_zero.mp hp0).resolve_left (sub_ne_zero.mpr hrs)
  rw [hp0',zero_add] at hsum3
  exact ⟨hp0',hsum3⟩

#print axioms seed_diagonal
#print axioms nonzero_sum_projectors
end RankFiveQ1DistinctSeedAlgebra
