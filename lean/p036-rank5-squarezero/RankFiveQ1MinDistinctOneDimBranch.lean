import RankFiveQ1MinDistinctOneDimSource
import RankFiveQ1MinDistinctRestricted
import RankFiveQ1MinDistinctCases
import RankFiveQ1MinDistinctCoefficients

noncomputable section
namespace RankFiveQ1MinDistinctOneDimBranch
open RankFiveQ1GeneralizedProjection RankFiveQ1FullBlocks RankFiveQ1DistinctNilPart
open RankFiveQ1MinDistinctFrame RankFiveQ1MinDistinctRankLine RankFiveQ1MinDistinctRestricted
open RankFiveQ1MinDistinctOneDimSource RankFiveQ1MinDistinctPaths
open RankFiveQ1RestrictedCoefficients RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1DoubleWord
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Oriented case with actual one-dimensional other root. Input
dimensions and direct sum decomposition come from the checked frame
theorem, not from any assumed coordinate normal form. -/
theorem branch_41 [Infinite K][FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(T:Projections B r s)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (hF:Facts A B r s T)
    (hP2:∀x,quad B (-(r+s)) (r*s) (quad B (-(r+s)) (r*s) x)=0)
    (v w:W)(hjv:T.J v=0)(hJp:T.P (T.J w)=-T.P (A (T.P v)))(hnp:T.P (T.J w)≠0)
    (hJq:∀x,T.Q (T.J x)=0)(hnQ:T.Q≠0)
    (hR:LinearMap.range T.P=(LinearMap.range T.P⊓LinearMap.ker T.J)⊔Submodule.span K {T.P w})
    (hdR:Module.finrank K ↥(LinearMap.range T.P⊓LinearMap.ker T.J)≤3)
    (hdQ:Module.finrank K (LinearMap.range T.Q)≤1)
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
  let X:=P (A wr)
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
  have hline:=diagonal_line P J A T.PP T.JP u (pp _) hJu ht hjA hx hdR
  obtain ⟨z0,hz0⟩:∃z0,Q z0≠0:=by
    by_contra hn
    push_neg at hn
    apply hnQ;ext x;exact hn x
  let z:=Q z0
  have hz:z≠0:=hz0
  have hRz:LinearMap.range Q=Submodule.span K {z}:=span_of_rank_le_one _ hdQ z hz ⟨z0,rfl⟩
  have qsp(x:W):∃c:K,c • z=Q x:=by
    have hm:Q x∈LinearMap.range Q:=⟨x,rfl⟩
    rw [hRz] at hm
    exact Submodule.mem_span_singleton.mp hm
  -- The one-dimensional nilpotent diagonal on Q's range is zero.
  obtain ⟨κ,hκ⟩:=qsp (A z)
  have hQAz:Q (A z)=0:=by
    have hh:=hy z (hJQ z0)
    have h':Q (A (Q (A z)))=0:=hh
    rw [←hκ,map_smul,map_smul,←hκ,smul_smul] at h'
    have hk:κ=0:=by
      have hh:κ*κ=0:=(smul_eq_zero.mp h').resolve_right hz
      exact (mul_eq_zero.mp hh).elim id id
    rw [←hκ,hk,zero_smul]
  have Y0(x:W):Q (A (Q x))=0:=by
    obtain ⟨c,hc⟩:=qsp x
    rw [←hc,map_smul,map_smul,hQAz,smul_zero]
  let p:=A z
  have hQp:Q p=0:=hQAz
  have hPp:P p=p:=by have hh:=sum p;rw [hQp,add_zero] at hh;exact hh
  have hPAt:P (A t)=0:=hx u hJu
  have hPAp:P (A p)=0:=by
    have hh:=hx z (hJQ z0)
    change P (A (P p))=0 at hh
    rwa [hPp] at hh
  obtain ⟨k,hk⟩:=qsp (A p)
  have hAp:A p=0:=by
    have h1:A p=k • z:=by rw [←sum (A p),hPAp,←hk,zero_add]
    have hh:=hA z
    change A (A (A p))=0 at hh
    rw [h1,map_smul,map_smul,h1,smul_smul] at hh
    have hk0:k=0:=by
      have he:k*k=0:=(smul_eq_zero.mp hh).resolve_right hz
      exact (mul_eq_zero.mp he).elim id id
    rw [h1,hk0,zero_smul]
  obtain ⟨α,hα⟩:=qsp (A u)
  have hAu:A u=t+α • z:=by rw [←sum (A u),←hα]
  obtain ⟨β,hβ⟩:=qsp (A t)
  have hAt:A t=β • z:=by rw [←sum (A t),hPAt,←hβ,zero_add]
  obtain ⟨c,hc'⟩:=qsp (A wr)
  have hAw:A wr=X+c • z:=by rw [←sum (A wr),←hc']
  obtain ⟨ν,hν⟩:=qsp v
  obtain ⟨γ,hγ⟩:=qsp w
  have hve:v=u+ν • z:=by rw [hν];exact (sum v).symm
  have hwe:w=wr+γ • z:=by rw [hγ];exact (sum w).symm
  have hBu:B u=r • u:=by rw [split,pp,qp,smul_zero,add_zero,hJu,add_zero]
  have hBz:B z=s • z:=by rw [split,pq,qq,smul_zero,zero_add,hJQ,add_zero]
  have hBw:B wr=r • wr-t:=by rw [split,pp,qp,smul_zero,add_zero,hjwr];module
  have ce(x:W):C x=(r-s) • (P (A (P x))-Q (A (Q x)))+A (J x):=congrArg (fun f:E=>f x) hF.expansion
  have de(x:W):D x=(r-s) • (P (J x)-Q (J x)):=congrArg (fun f:E=>f x) (nil_part B r s T hP2).2
  have hCu:C u=(r-s) • t:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hJu,map_zero,add_zero]
  have hCt:C t=0:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hPAt,hJt,map_zero,smul_zero,zero_add]
  have hCp:C p=0:=by rw [ce,hPp,hQp,map_zero,map_zero,sub_zero,hPAp,hjA,smul_zero,map_zero,zero_add]
  have hCz:C z=0:=by rw [ce,pq,map_zero,map_zero,Y0,sub_zero,hJQ,map_zero,smul_zero,zero_add]
  have hCw:C wr=(r-s) • X-β • z:=by rw [ce,pp,qp,map_zero,map_zero,sub_zero,hjwr,map_neg,hAt];module
  have hDu:D u=0:=(T.kernel _).mp hJu
  have hDt:D t=0:=(T.kernel _).mp hJt
  have hDp:D p=0:=(T.kernel _).mp (hjA z)
  have hDz:D z=0:=(T.kernel _).mp (hJQ z0)
  have hDw:D wr=-(r-s) • t:=by rw [de,hjwr,map_neg,map_neg,pp,qp,neg_zero,sub_zero,smul_neg,←neg_smul]
  rw [hve,hwe] at h2 h3
  rw [hwe,hve] at h4
  rw [hwe] at h5
  obtain ⟨hX,hβp,hab,hcp⟩:=source_41 A B C D Q ε r s α β c ν γ u t p z wr X
    hrs hc hz hAu hAt rfl hAp hAw hBu hBz hBw hCu hCt hCp hCz hCw hDu hDt hDp hDz hDw (qq _) hQp h2 h3 h4 h5
  have hspan(x:W):∃a b c:K,A x=a • t+b • p+c • z:=by
    have hm:P x∈LinearMap.range P:=⟨x,rfl⟩
    rw [hR] at hm
    obtain ⟨y,hy,y',hy',he⟩:=Submodule.mem_sup.mp hm
    obtain ⟨k,rfl⟩:=Submodule.mem_span_singleton.mp hy'
    obtain ⟨a,ha'⟩:=Submodule.mem_span_singleton.mp (hline y ((range_fixed _ T.PP _).mp hy.1) hy.2)
    obtain ⟨b,hb'⟩:=qsp (A y)
    obtain ⟨d,hd'⟩:=qsp x
    have hyA:A y=a • t+b • z:=by rw [ha',hb',sum]
    refine ⟨a+k*(ε-r),d-k*(α/(r-s)),b+k*c,?_⟩
    rw [←sum x,←he,←hd',map_add,map_add,map_smul,map_smul,hyA,hAw,hX]
    module
  have hJp':P (J w)=-t:=hJp
  exact one_dim_paths A B r s T (nil_part B r s T hP2).1 hjA w t p z β c (ε-r) (-(α/(r-s))) γ
    (pp _) (qp _) hPp hQp (pq _) (qq _) hAt hAp rfl hβp hab hcp hspan
    (by rw [hAw,hX];module) (by rw [←hγ,map_smul]) hJp' (hJq w)

#print axioms branch_41
end RankFiveQ1MinDistinctOneDimBranch