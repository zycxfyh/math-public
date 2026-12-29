import RankFiveQ1IdempotentDistinctSource
import RankFiveQ1MinDistinctFinal

noncomputable section
namespace RankFiveQ1IdempotentDistinctOriented
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1GeneralizedProjection RankFiveQ1FullBlocks RankFiveQ1DistinctNilPart
open RankFiveQ1MinDistinctCoefficients RankFiveQ1MinDistinctRestricted RankFiveQ1MinDistinctStructure
open RankFiveQ1MinWordClosure RankFiveQ1MinDistinctGate RankFiveQ1DoubleWord RankFiveQ1DistinctTail
open RankFiveQ1IdempotentRestricted RankFiveQ1IdempotentDistinctSource
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- All distinct-root cubic word bounds when the only possibly nonsemisimple
root is epsilon, distinct from 1/2. No dimension cap. Idempotency itself is
used upstream to ensure the other root has zero projected nil part. -/
theorem oriented [Infinite K][FiniteDimensional K W]
    (A B:E)(r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(hr:2*r-1≠0)(T:Projections B r s)
    (ha:Affine A B 1 r (-(r+s)) (r*s))(hA:FourZero A)
    (hF:Facts A B r s T)(hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(gen:Gen A B v w)(hv:quad B (-(r+s)) (r*s) v=0)
    (h1:quad B (-(r+s)) (r*s) w+crossLinear A B (-(r+s)) v=0)
    (hnq:∀x,T.Q (T.J x)=0)
    (h2:quad B (-(r+s)) (r*s) (B w+(r-1) • w+(2:K) • A v)+crossLinear A B (-(r+s)) ((2:K) • B v-v+w)+A (A v)=0)
    (h4:crossLinear A B (-(r+s)) (A w)+A (A (B w+(r-1) • w+(2:K) • A v))=0):
    (∀l:List Bool,3≤l.count true→word A B l=0) ∧
    (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  let C:=crossLinear A B (-(r+s))
  let D:=quad B (-(r+s)) (r*s)
  let u:=P v
  let z:=Q v
  let wr:=P w
  let ws:=Q w
  let t:=P (A u)
  let h:=P (A wr)
  let f:=Q (A wr)
  let g:=A (Q (A u))
  let k:=A (A z)
  let y:=Q (A ws)
  have hp(x:W):P (P x)=P x:=congrArg (fun f:E=>f x) T.PP
  have hq(x:W):Q (Q x)=Q x:=congrArg (fun f:E=>f x) T.QQ
  have hpq(x:W):P (Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have hqp(x:W):Q (P x)=0:=congrArg (fun f:E=>f x) T.QP
  have hsum(x:W):P x+Q x=x:=congrArg (fun f:E=>f x) T.sum
  have hsplit(x:W):B x=r • P x+s • Q x+J x:=congrArg (fun f:E=>f x) T.split
  have hjp(x:W):J (P x)=P (J x):=congrArg (fun f:E=>f x) T.JP
  have hjq(x:W):J (Q x)=Q (J x):=congrArg (fun f:E=>f x) T.JQ
  have hJJ:J*J=0:=(nil_part B r s T hP2).1
  have hJ2(x:W):J (J x)=0:=congrArg (fun f:E=>f x) hJJ
  have hJA(x:W):J (A x)=0:=(T.kernel _).mpr (hF.intoKernel x)
  have hJv:J v=0:=(T.kernel _).mpr hv
  obtain ⟨hseedP,hseedQ⟩:=nil_seed A B r s hrs T hF hP2 v w hv h1
  have hJw:J w= -t:=by rw [←hsum (J w),hnq,add_zero];exact hseedP
  have hJwr:J wr= -t:=by change J (P w)= -t;rw [hjp];exact hseedP
  have hJu:J u=0:=by change J (P v)=0;rw [hjp,hJv,map_zero]
  have hJz:J z=0:=by change J (Q v)=0;rw [hjq,hnq]
  have hJws:J ws=0:=by change J (Q w)=0;rw [hjq,hnq]
  have hJt:J t=0:=by change J (P (A u))=0;rw [hjp,hJA,map_zero]
  have hYz:Q (A z)=0:=by rw [hnq] at hseedQ;exact (neg_eq_zero.mp hseedQ.symm)
  have hAw:A wr=h+f:=(hsum (A wr)).symm
  have hBu:B u=r • u:=by rw [hsplit];simp [u,hp,hqp,hJu]
  have hBz:B z=s • z:=by rw [hsplit];simp [z,hq,hpq,hJz]
  have hBwr:B wr=r • wr-t:=by rw [hsplit];simp [wr,hp,hqp,hJwr,sub_eq_add_neg]
  have hBws:B ws=s • ws:=by rw [hsplit];simp [ws,hq,hpq,hJws]
  have hBt:B t=r • t:=by rw [hsplit];simp [t,hp,hqp,hJt]
  have hD(x:W):D x=(r-s) • (P (J x)-Q (J x)):=by
    have hh:=congrArg (fun F:E=>F x) (nil_part B r s T hP2).2
    simpa [D,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply] using hh
  have hDu:D u=0:=by rw [hD,hJu];simp
  have hDz:D z=0:=by rw [hD,hJz];simp
  have hDwr:D wr=-(r-s) • t:=by rw [hD,hJwr];simp [t,hp,hqp];module
  have hDws:D ws=0:=by rw [hD,hJws];simp
  have hDt:D t=0:=by rw [hD,hJt];simp
  have hC(x:W):C x=(r-s) • (P (A (P x))-Q (A (Q x)))+A (J x):=
    congrArg (fun F:E=>F x) hF.expansion
  have hCu:C u=(r-s) • t:=by rw [hC];simp [u,t,hp,hqp,hJu]
  have hCz:C z=0:=by rw [hC];simp [z,hq,hpq,hYz,hJz]
  have hCwr:C wr=(r-s) • h-A t:=by rw [hC];simp [wr,h,hp,hqp,hJwr,sub_eq_add_neg]
  have hCws:C ws=-(r-s) • y:=by rw [hC];simp [ws,y,hq,hpq,hJws];module
  obtain ⟨hXA,hYA,_,_⟩:=restricted_facts A B r r s hrs T hF ha hA
  have paths:=restricted_paths A B r r s hrs T hF ha hA
  have hP_A_t:P (A t)=0:=hXA u hJu
  have hCt:C t=0:=by rw [hC];simp [t,hp,hqp,hJt,hP_A_t]
  have hA2u:A (A u)=A t+g:=by
    change A (A u)=A (P (A u))+A (Q (A u))
    rw [←map_add,hsum]
  have hP_A_z:P (A z)=A z:=by have hh:=hsum (A z);rw [hYz,add_zero] at hh;exact hh
  have hPk:P k=0:=by
    have hh:=hXA z hJz
    change P (A (P (A z)))=0 at hh
    rw [hP_A_z] at hh
    exact hh
  have hQk:Q k=k:=by have hh:=hsum k;rw [hPk,zero_add] at hh;exact hh
  have hQg:Q g=0:=hYA u hJu
  have hPg:P g=g:=by have hh:=hsum g;rw [hQg,add_zero] at hh;exact hh
  have hA2t:A (A t)=0:=by
    change A (A (P (A u)))=0
    have hp0:A (P (A (P (A u))))=0:=paths.gate3 u hJu true true
    have hq0:A (Q (A (P (A u))))=0:=paths.gate3 u hJu false true
    rw [←hsum (A (P (A u))),map_add,hp0,hq0,add_zero]
  have hAg:A g=0:=by
    change A (A (Q (A u)))=0
    have hp0:A (P (A (Q (A u))))=0:=paths.gate3 u hJu true false
    have hq0:A (Q (A (Q (A u))))=0:=paths.gate3 u hJu false false
    rw [←hsum (A (Q (A u))),map_add,hp0,hq0,add_zero]
  have hAk:A k=0:=paths.cube z hJz
  have huZ:u+z=v:=hsum v
  have hwS:wr+ws=w:=hsum w
  have h2':D (B (wr+ws)+(r-1) • (wr+ws)+(2:K) • A (u+z))+
      C ((2:K) • B (u+z)-(u+z)+(wr+ws))+A (A (u+z))=0:=by
    rw [huZ,hwS];exact h2
  obtain ⟨hhg,hky⟩:=second_source A B C D P Q r s hrs u z wr ws t h g k y
    hBu hBz hBwr hBws hCu hCz hCwr hCws hDu hDz hDwr hDws hDt hF.intoKernel
    hA2u rfl (hp _) hPg hPk (hpq _) (hqp _) hQg hQk (hq _) h2'
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hAh:A h=0:=by
    have hh:=congrArg A hhg
    rw [map_add,map_smul,hAg,add_zero,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left hδ
  have hAy:A y=0:=by
    have hh:=congrArg A hky
    rw [hAk,map_smul] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left hδ
  have hlin:=linear_operator A B r r s ha hF.intoKernel wr
  have hCAwr:C (A wr)=0:=linear_generalized A B C r wr t hBwr hBt hCt hlin
  have hYf:Q (A f)=0:=by
    have hh:=hCAwr
    rw [hC,hJA,map_zero,add_zero,show P (A wr)=h from rfl,show Q (A wr)=f from rfl,
      hAh,map_zero,zero_sub,smul_neg,neg_eq_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left hδ
  have hCAws:C (A ws)=0:=by rw [hC,hJA,hXA ws hJws,hYA ws hJws];simp
  have hA2wr:A (A wr)=A f:=by rw [hAw,map_add,hAh,zero_add]
  have hPar:P (A f)=A f:=by have hh:=hsum (A f);rw [hYf,add_zero] at hh;exact hh
  have hA2ws:A (A ws)=A (P (A ws)):=by
    calc
      _=A (P (A ws)+Q (A ws)):=congrArg A (hsum (A ws)).symm
      _=_:=by rw [map_add,show Q (A ws)=y from rfl,hAy,add_zero]
  have hPas:P (A (A ws))=0:=by rw [hA2ws];exact hXA ws hJws
  have hQas:Q (A (A ws))=A (A ws):=by have hh:=hsum (A (A ws));rw [hPas,zero_add] at hh;exact hh
  have h4':C (A (wr+ws))+A (A (B (wr+ws)+(r-1) • (wr+ws)+(2:K) • A (u+z)))=0:=by
    rw [huZ,hwS];exact h4
  have hAf_and_ws:A f=0 ∧ A (A ws)=0:=by
    by_cases hc:(s-r)*(2*s-1)=0
    · have hs2:2*s-1=0:=(mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hrs.symm)
      have hs':r+s-1≠0:=by intro hh;apply hr;linear_combination 2*hh-hs2
      exact fourth_source A B C P Q r s u z wr ws t (A f) (A (A ws))
        hBwr hBws hCAwr hCAws (paths.cube u hJu) (paths.cube z hJz) hA2t
        hA2wr rfl hPar hYf hPas hQas hr hs' h4'
    · have hz0:A (A ws)=0:=by
        have hh:=paths.nonzeroQ hc ws hJws
        change A (A (Q (Q w)))=0 at hh
        rw [hq] at hh
        exact hh
      have hw0:A (A wr)=0:=fourth_source_nonzero A B C r s u z wr ws t hBwr hBws
        hCAwr hCAws (paths.cube u hJu) (paths.cube z hJz) hA2t hz0 hr h4'
      rw [hA2wr] at hw0
      exact ⟨hw0,hz0⟩
  have hwr_gate(i:Bool):A ((if i then P else Q) (A wr))=0:=by
    cases i <;> first | exact hAh | exact hAf_and_ws.1
  have hws_gate(i:Bool):A ((if i then P else Q) (A ws))=0:=paths.gate2 ws hJws hAf_and_ws.2 i
  have hJw_gate(i:Bool):A ((if i then P else Q) (A (J w)))=0:=by
    rw [hJw,map_neg,map_neg,map_neg,neg_eq_zero]
    exact paths.gate3 u hJu i true
  have hline:∀x,J x∈Submodule.span K {J w}:=by
    have hpLine:∀x,P (J x)∈Submodule.span K {P (J w)}:=
      (projected_nil_lines A B r s T v w gen (by ext x;exact hJA x) hJJ hJv).1
    intro x
    have hx:P (J x)=J x:=by have hh:=hsum (J x);rw [hnq,add_zero] at hh;exact hh
    have hw:P (J w)=J w:=by have hh:=hsum (J w);rw [hnq,add_zero] at hh;exact hh
    simpa [hx,hw] using hpLine x
  apply lift_gates A B r s T hJJ hJA w
  · intro i j x
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hline x)
    let x0:=x-c • wr
    have hJx0:J x0=0:=by
      dsimp [x0];rw [map_sub,map_smul,hJwr,←hJw,hc,sub_self]
    have hx:x=x0+c • wr:=by dsimp [x0];abel
    rw [hx,map_add,map_smul,map_add,map_smul,map_add,map_smul,map_add,map_smul,map_add,map_smul,
      paths.gate3 x0 hJx0 i j,hwr_gate j,map_zero,map_zero,smul_zero,add_zero]
  · intro i j
    cases j
    · exact hws_gate i
    · exact hwr_gate i
  · intro i j
    cases j
    · change A ((if i then P else Q) (A (Q (J w))))=0
      have he:Q (J w)=0:=hnq w
      rw [he,map_zero,map_zero,map_zero]
    · have hh:P (J w)=J w:=by have h:=hsum (J w);rw [hnq,add_zero] at h;exact h
      change A ((if i then P else Q) (A (P (J w))))=0
      rw [hh];exact hJw_gate i

#print axioms oriented
end RankFiveQ1IdempotentDistinctOriented