import RankFiveQ1MinDistinctTwoFrame
import RankFiveQ1MinDistinctTwoDimSource
import RankFiveQ1MinDistinctCoefficients
import RankFiveQ1MinDistinctCases

noncomputable section
namespace RankFiveQ1MinDistinctTwoDimBranch
open RankFiveQ1GeneralizedProjection RankFiveQ1FullBlocks RankFiveQ1DistinctNilPart
open RankFiveQ1MinDistinctFrame RankFiveQ1MinDistinctRankLine RankFiveQ1MinDistinctRestricted
open RankFiveQ1MinDistinctTwoFrame RankFiveQ1MinDistinctTwoDimSource
open RankFiveQ1MinDistinctScalar RankFiveQ1MinDistinctPaths RankFiveQ1MinDistinctCoefficients
open RankFiveQ1RestrictedCoefficients RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- The oriented 3+2 frame. Every action and coefficient is derived
from original affine/train hypotheses, native projection and small
dimension; no assumed classification of arbitrary matrices. -/
theorem branch_32 [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hF:Facts A B r s T)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(hjv:T.J v=0)(hJp:T.P (T.J w)=-T.P (A (T.P v)))(hnp:T.P (T.J w)≠0)
    (hJvs:T.Q (A (T.Q v))=0)(hJq:∀x,T.Q (T.J x)=0)
    (hR:LinearMap.range T.P=(LinearMap.range T.P⊓LinearMap.ker T.J)⊔Submodule.span K {T.P w})
    (hdR:Module.finrank K ↥(LinearMap.range T.P⊓LinearMap.ker T.J)≤2)
    (hdQ:Module.finrank K (LinearMap.range T.Q)≤2)
    (h2:quad B (-(r+s)) (r*s) (B w+(ε-1) • w+(2:K) • A v)+
      crossLinear A B (-(r+s)) ((2:K) • B v-v+w)+A (A v)=0)
    (h3:quad B (-(r+s)) (r*s) (A w)+crossLinear A B (-(r+s)) (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0)
    (h4:crossLinear A B (-(r+s)) (A w)+A (A (B w+(ε-1) • w+(2:K) • A v))=0)
    (h5:A (A (A w))=0):
    (∀l:List Bool,3≤l.count true→word A B l=0)∧
    (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  let P:=T.P
  let Q:=T.Q
  let J:=T.J
  let C:=crossLinear A B (-(r+s))
  let D:=quad B (-(r+s)) (r*s)
  let u:=P v
  let t:=P (A u)
  let wr:=P w
  let vs:=Q v
  let ws:=Q w
  let X:=P (A wr)
  let z1:=Q (A u)
  let z2:=Q (A t)
  let c:=Q (A wr)
  let Y:=Q*A*Q
  have pp(x:W):P (P x)=P x:=congrArg (fun f:E=>f x) T.PP
  have qq(x:W):Q (Q x)=Q x:=congrArg (fun f:E=>f x) T.QQ
  have pq(x:W):P (Q x)=0:=congrArg (fun f:E=>f x) T.PQ
  have qp(x:W):Q (P x)=0:=congrArg (fun f:E=>f x) T.QP
  have jp(x:W):J (P x)=P (J x):=congrArg (fun f:E=>f x) T.JP
  have jq(x:W):J (Q x)=Q (J x):=congrArg (fun f:E=>f x) T.JQ
  have sum(x:W):P x+Q x=x:=congrArg (fun f:E=>f x) T.sum
  have split(x:W):B x=r • P x+s • Q x+J x:=congrArg (fun f:E=>f x) T.split
  have hjA (x:W):J (A x)=0:=(T.kernel _).mpr (hF.intoKernel x)
  have ht:t≠0:=by intro h;change P (J w)=-t at hJp;rw [h,neg_zero] at hJp;exact hnp hJp
  have hjwr:J wr=-t:=by rw [jp];exact hJp
  have hJQ (x:W):J (Q x)=0:=by rw [jq,hJq]
  have hJu:J u=0:=by rw [jp,hjv,map_zero]
  have hJt:J t=0:=by rw [jp,hjA,map_zero]
  obtain ⟨hx,hy,hcx,hcy⟩:=restricted_facts A B ε r s hrs T hF ha hA
  have hc:(r-ε)*(2*r-1)=0:=by by_contra h;exact ht (hcx h v hjv)
  obtain ⟨span2,off_line⟩:=two_frame P Q J A T.PP T.PQ T.JP u (pp _) hJu ht hjA hJQ hx hdR
  obtain ⟨g,hgt,hg⟩:=line_coordinate (K:=K) t ht
  let f:W→ₗ[K]K:=g.comp (P*A*Q)
  have hPAt:P (A t)=0:=hx u hJu
  have hAu:A u=t+z1:=(sum (A u)).symm
  have hAt:A t=z2:=by have hh:=sum (A t);rw [hPAt,zero_add] at hh;exact hh.symm
  have hAw:A wr=X+c:=(sum (A wr)).symm
  have hYq(x:W):Q (Y x)=Y x:=qq _
  have hYp(x:W):P (Y x)=0:=pq _
  have hAq(y:W)(h:y=Q y):A y=f y • t+Y y:=by
    have hm:=off_line y
    have hfy:P (A (Q y))=f y • t:=hg _ hm
    have hP':P (A y)=f y • t:=by rw [←h] at hfy;exact hfy
    have hQ':Q (A y)=Y y:=by change Q (A y)=Q (A (Q y));rw [←h]
    exact (sum (A y)).symm.trans (by rw [hP',hQ'])
  have hAq'(y:W)(h:Q y=y):A y=f y • t+Y y:=hAq y h.symm
  have hY1:Y z1=0:=by change Q (A (Q (Q (A u))))=0;rw [qq];exact hy u hJu
  have hY2:Y z2=0:=by change Q (A (Q (Q (A t))))=0;rw [qq];exact hy t hJt
  have hYv:Y vs=0:=by change Q (A (Q (Q v)))=0;rw [qq];exact hJvs
  have hYY (x:W):Y (Y x)=0:=by
    have hh:=hy (Q x) (hJQ x)
    change Q (A (Q (A (Q x))))=0 at hh
    change Q (A (Q (Q (A (Q x)))))=0
    rwa [qq]
  have hAz2:A z2=f z2 • t:=by rw [hAq' _ (qq _),hY2,add_zero]
  have hf2:f z2=0:=by
    have hh:=hA t
    rw [hAt,hAz2,map_smul,hAt,map_smul,hAz2,smul_smul] at hh
    have hs:(f z2)*(f z2)=0:=(smul_eq_zero.mp hh).resolve_right ht
    exact (mul_eq_zero.mp hs).elim id id
  have hBu:B u=r • u:=by rw [split,pp,qp,smul_zero,add_zero,hJu,add_zero]
  have hBt:B t=r • t:=by rw [split,pp,qp,smul_zero,add_zero,hJt,add_zero]
  have hBw:B wr=r • wr-t:=by rw [split,pp,qp,smul_zero,add_zero,hjwr];module
  have hBq(y:W)(h:Q y=y):B y=s • y:=by
    have hp:P y=0:=by rw [←h,pq]
    have hj:J y=0:=by rw [←h,hJQ]
    rw [split,hp,h,hj,smul_zero,zero_add,add_zero]
  have ce(x:W):C x=(r-s) • (P (A (P x))-Q (A (Q x)))+A (J x):=congrArg (fun f:E=>f x) hF.expansion
  have hCu:C u=(r-s) • t:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hJu,map_zero,add_zero]
  have hCt:C t=0:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hPAt,hJt,map_zero,smul_zero,zero_add]
  have hCw:C wr=(r-s) • X-z2:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hjwr,map_neg,hAt];module
  have hCq(y:W)(h:Q y=y):C y=-(r-s) • Y y:=by
    have hp:P y=0:=by rw [←h,pq]
    have hj:J y=0:=by rw [←h,hJQ]
    rw [ce,hp,map_zero,map_zero,zero_sub,hj,map_zero,add_zero,smul_neg,←neg_smul]
    rfl
  have hDu:D u=0:=(T.kernel _).mp hJu
  have hDt:D t=0:=(T.kernel _).mp hJt
  have hDq(y:W)(h:Q y=y):D y=0:=(T.kernel _).mp (by rw [←h,hJQ])
  have hDw:D wr=-(r-s) • t:=by
    change quad B (-(r+s)) (r*s) wr=-(r-s) • t
    rw [(nil_part B r s T hP2).2]
    change (r-s) • (P (J wr)-Q (J wr))=_
    rw [hjwr,map_neg,map_neg,pp,qp,neg_zero,sub_zero,smul_neg,←neg_smul]
  have hCL:=linear_operator A B ε r s ha hF.intoKernel wr
  have hAAC:A (A (C u))=-(r+s-1) • A (A (A u)):=by simpa only [Module.End.mul_apply,LinearMap.neg_apply,LinearMap.smul_apply,←neg_smul] using congrArg (fun f:E=>f u) hF.AAC
  have hve:v=u+vs:=(sum v).symm
  have hwe:w=wr+ws:=(sum w).symm
  rw [hve,hwe] at h2 h3
  rw [hwe,hve] at h4
  rw [hwe] at h5
  let b:=ε-r-f z1/(r-s)
  obtain ⟨hX,h2s,h3r,h3s,h4r,h4s,h5s,hYc,hop⟩:=
    source_32 A B C D Q Y f ε r s u t wr vs ws z1 z2 c X
      hrs ht hc (qp _) (qp _) (qp _) (qq _) (qq _) (qq _) (qq _) (qq _) hYq
      hAu hAt hAw hAq' hYv hY1 hY2 hf2 hYY hBu hBt hBw hBq
      hCu hCt hCw hCq hDu hDt hDw hDq h2 h3 h4 h5 hCL hAAC
  change X=b • t at hX
  have hβ:b=ε-r-f z1/(r-s):=rfl
  have hfc:f c=0 ∧ f (Y ws)=0 ∧ b • z2=0 ∧ f ws • z2=0 ∧ f z1 • z2=0 ∧
      (∀x,f (Y x) • z2=0):=by
    by_cases hy0:Y=0
    · have hYws:Y ws=0:=by rw [hy0,LinearMap.zero_apply]
      have h3r':(r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c=0:=by simpa [hYws] using h3r
      have h2':f vs • z2=0:=by simpa [hYws] using h2s
      have h3s':(r-ε+b+(2*s-1)*f vs+f ws) • z2=0:=by simpa [hYc,hYws] using h3s
      have h4r':(r+ε-1)*f c=0:=by simpa [hYws] using h4r
      have h4s':((r+ε-1)*b+(s+ε-1)*f ws+2*f z1) • z2=0:=by simpa [hYc] using h4s
      have h5':f c • z2=0:=by simpa [hYws] using h5s
      obtain ⟨hc0,hb0,hw0,hz0⟩:=two_dim_other_zero ε r s (f z1) b (f c) (f ws) (f vs) z2 hrs hc hβ h2' h3r' h3s' h4r' h4s' h5' hop
      simp [hc0,hb0,hw0,hz0,hy0]
    · have hcS:(s-ε)*(2*s-1)=0:=by
        by_contra hn
        apply hy0;ext x
        change Q (A (Q x))=0;have hh:=hcy hn (Q x) (hJQ x);change Q (A (Q (Q x)))=0 at hh;rw [qq] at hh;exact hh
      have hk:z2≠0→∀x,Y x=0→f x=0:=by
        intro hn x hYx
        let U:=LinearMap.range Q
        have stab:∀y∈U,Y y∈U:=fun y _=>⟨A (Q y),rfl⟩
        let Ys:Module.End K U:=Y.restrict stab
        let zs:U:=⟨z2,⟨A t,rfl⟩⟩
        have hzs:zs≠0:=by intro h;apply hn;exact congrArg Subtype.val h
        have hYzs:Ys zs=0:=by apply Subtype.val_injective;exact hY2
        have hYs:Ys≠0:=by
          intro h
          apply hy0;ext y
          let z:U:=⟨Q y,⟨y,rfl⟩⟩
          have he:=congrArg (fun T:Module.End K U=>T z) h
          have he':Y (Q y)=0:=congrArg Subtype.val he
          change Q (A (Q y))=0
          simpa [Y,Module.End.mul_apply,qq] using he'
        have hker:=kernel_line_of_nonzero Ys hdQ hYs zs hzs hYzs
        let xs:U:=⟨Q x,⟨x,rfl⟩⟩
        have hxs:xs∈LinearMap.ker Ys:=by
          change Ys xs=0;apply Subtype.val_injective
          change Q (A (Q x))=0 at hYx;change Q (A (Q (Q x)))=0;rw [qq];exact hYx
        rw [hker] at hxs
        obtain ⟨k,he⟩:=Submodule.mem_span_singleton.mp hxs
        have hq':k • z2=Q x:=congrArg Subtype.val he
        change g (P (A (Q x)))=0
        rw [←hq',map_smul,map_smul,hAz2,hf2,zero_smul,map_zero,smul_zero,map_zero]
      exact two_dim_other_nonzero ε r s b Y f z1 z2 vs ws c hrs hTwo hc hcS hY1 hY2 hYv hYc hYY hk h2s h4r h4s h5s
  obtain ⟨hfcz,hfyw,hb,hfw,hfz1,hfy⟩:=hfc
  have himage(x:W):∃k:K,∃y:W,P y=0∧Q y=y∧Y y=0∧f y • z2=0∧A x=k • t+y:=by
    have hm:P x∈LinearMap.range P:=⟨x,rfl⟩
    rw [hR] at hm
    obtain ⟨y,hy,y',hy',he⟩:=Submodule.mem_sup.mp hm
    obtain ⟨k,rfl⟩:=Submodule.mem_span_singleton.mp hy'
    obtain ⟨a,d,he'⟩:=span2 y ((range_fixed P T.PP _).mp hy.1) hy.2
    refine ⟨a+k*b+f (Q x),a • z1+d • z2+k • c+Y (Q x),?_,?_,?_,?_,?_⟩
    · simp [map_add,map_smul,pq,hYp,z1,z2,c]
    · simp [map_add,map_smul,qq,hYq,z1,z2,c]
    · simp [map_add,map_smul,hY1,hY2,hYc,hYY]
    · simp only [map_add,map_smul,smul_eq_mul,hf2,hfcz,mul_zero,add_zero];rw [add_smul,←smul_smul,hfz1,smul_zero,hfy,add_zero]
    · have he0:x=(a • u+d • t)+k • wr+Q x:=by
        calc
          x=P x+Q x:=(sum x).symm
          _=y+k • wr+Q x:=by rw [he]
          _=_:=by rw [he']
      calc
        A x=A ((a • u+d • t)+k • wr+Q x):=congrArg A he0
        _=_:=by
          simp only [map_add,map_smul,hAu,hAt,hAw,hX,hAq' _ (qq _)]
          module
  exact two_dim_paths A B Y f r s T (nil_part B r s T hP2).1 hjA w t z2 c b
    (pp _) (qp _) (pq _) (qq _) (pq _) (qq _) hYp hYq hYY hf2 hY2 hAt hAq'
    himage (by rw [hAw,hX]) hfcz hYc hb hfw hfyw hJp (hJq w)

#print axioms branch_32
end RankFiveQ1MinDistinctTwoDimBranch