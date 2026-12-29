import P036F3SingleZeroTransfer
import P036F3SplitFullAlgebra
/- Static universal operator relations. No FiniteDimensional typeclass,
   no F2/source or monogenic input in this operator layer. -/
noncomputable section
namespace P036F3SplitUpper12
open Module P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseNil P036F3Irreducible
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def m0(T:Ew):Ew:=T*T-1
def mp(T A:Ew):Ew:=(T+A)*(T+A)-1
def mm(T A:Ew):Ew:=(T-A)*(T-A)-1
def cp(T A:Ew):Ew:=(T-A)*(T+A)-1
def cm(T A:Ew):Ew:=(T+A)*(T-A)-1
def zz(T A:Ew):Ew:=T*A-A*T
def ll(T A:Ew):Ew:=T*T-1+A*A
def ss(T A:Ew):Ew:=T*A+A*T
def splitKernel(T A:Ew):Submodule F W:=LinearMap.ker (mp T A) ⊓ LinearMap.ker (mm T A)

structure Rel (T A:Ew):Prop where
  a4:A^4=0
  z0:(m0 T)^2=0
  fp:mp T A*(A-mp T A)=0
  fm:mm T A*(-A-mm T A)=0
  pz:mp T A*zz T A=0
  mz:mm T A*zz T A=0
  pcp:mp T A*(cp T A)^2=0
  mcp:mm T A*(cp T A)^2=0
  pcm:mp T A*(cm T A)^2=0
  mcm:mm T A*(cm T A)^2=0

structure AltRel (T A:Ew):Prop where
  a4:A^4=0
  z0:(m0 T)^2=0
  r2:(ll T A)^2+(ss T A)^2-ss T A*A=0
  r3:ll T A*ss T A+ss T A*ll T A-ll T A*A=0
  lz:ll T A*zz T A=0
  sz:ss T A*zz T A=0
  lcp:ll T A*(cp T A)^2=0
  scp:ss T A*(cp T A)^2=0
  lcm:ll T A*(cm T A)^2=0
  scm:ss T A*(cm T A)^2=0

theorem alt_of_rel (T A:Ew)(h:Rel T A):AltRel T A:=by
  have hP:mp T A=ll T A+ss T A:=by unfold mp ll ss;noncomm_ring
  have hM:mm T A=ll T A-ss T A:=by unfold mm ll ss;noncomm_ring
  have hL:ll T A= -(mp T A+mm T A):=by
    calc _= -(2:Ew)*ll T A:=by rw [two_eq_neg_one Ew,neg_neg,one_mul]
         _=_:=by rw [hP,hM];noncomm_ring
  have hS:ss T A= -(mp T A-mm T A):=by
    calc _= -(2:Ew)*ss T A:=by rw [two_eq_neg_one Ew,neg_neg,one_mul]
         _=_:=by rw [hP,hM];noncomm_ring
  refine ⟨h.a4,h.z0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      _= -(2:Ew)*((ll T A)^2+(ss T A)^2-ss T A*A):=by
        rw [two_eq_neg_one Ew,neg_neg,one_mul]
      _=mp T A*(A-mp T A)+mm T A*(-A-mm T A):=by
        rw [hP,hM];noncomm_ring
      _=0:=by rw [h.fp,h.fm,add_zero]
  · calc
      _= -(2:Ew)*(ll T A*ss T A+ss T A*ll T A-ll T A*A):=by
        rw [two_eq_neg_one Ew,neg_neg,one_mul]
      _=mp T A*(A-mp T A)-mm T A*(-A-mm T A):=by
        rw [hP,hM];noncomm_ring
      _=0:=by rw [h.fp,h.fm,sub_self]
  · rw [hL,neg_mul,add_mul,h.pz,h.mz,add_zero,neg_zero]
  · rw [hS,neg_mul,sub_mul,h.pz,h.mz,sub_self,neg_zero]
  · rw [hL,neg_mul,add_mul,h.pcp,h.mcp,add_zero,neg_zero]
  · rw [hS,neg_mul,sub_mul,h.pcp,h.mcp,sub_self,neg_zero]
  · rw [hL,neg_mul,add_mul,h.pcm,h.mcm,add_zero,neg_zero]
  · rw [hS,neg_mul,sub_mul,h.pcm,h.mcm,sub_self,neg_zero]

theorem commutator_side (M T A U R:Ew)(hT:M*T=U*M)(hA:M*A=R*M)
    (hc:U*R=R*U):M*zz T A=0:=by
  unfold zz
  calc
    _=(M*T)*A-(M*A)*T:=by noncomm_ring
    _=(U*M)*A-(R*M)*T:=by rw [hT,hA]
    _=U*(M*A)-R*(M*T):=by noncomm_ring
    _=U*(R*M)-R*(U*M):=by rw [hA,hT]
    _=(U*R)*M-(R*U)*M:=by noncomm_ring
    _=0:=by rw [hc,sub_self]

theorem eval_split_quad_all (X:Ew):ev X (Ppoly 2 0)=X*X-1:=by
  have h0:(sc (0:F):Ew)=0:=by simp [sc]
  have h2:(sc (2:F):Ew)=-1:=by simp [sc,show (2:F)=-1 by decide]
  rw [eval_quad,h0,zero_mul,add_zero,h2,sub_eq_add_neg]

theorem eval_side_two_all(X:Ew):ev X [1,1,1]=(X-1)^2:=by
  have hlin:ev X [2,1]=X-1:=by
    simp [ev,sc,show (2:F)=-1 by decide,sub_eq_add_neg,add_comm]
  have heq:eqP [1,1,1] (mul [2,1] [2,1])=true:=by decide
  rw [ev_eqP X heq,ev_mul,hlin,pow_two]

theorem original_rel (T A:Ew)(h4:A^4=0)
    (hz:ev T (Ppoly 2 0)*(1-T*T)=0)
    (hp:ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A))=0)
    (hm:ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A))=0):
    Rel T A ∧ (∀x∈splitKernel T A,T x∈splitKernel T A) ∧
        (∀x∈splitKernel T A,A x∈splitKernel T A):=by
  let r:=rowFor 2 0
  have hi:r.p0=2∧r.p1=0:=rowFor_indices 2 0
  have hr:good r=true:=rowFor_good 2 0
  let Mp:=ev (T+A) (Ppoly r.p0 r.p1)
  let Mm:=ev (T-A) (Ppoly r.p0 r.p1)
  have eP:Mp=mp T A:=by simp only [Mp,hi.1,hi.2,eval_split_quad_all];rfl
  have eM:Mm=mm T A:=by simp only [Mm,hi.1,hi.2,eval_split_quad_all];rfl
  have hz0:ev T (Ppoly r.p0 r.p1)*(1-T*T)=0:=by simpa [hi.1,hi.2] using hz
  have hp0:ev (T+A) (Ppoly r.p0 r.p1)*(A+1-(T+A)*(T+A))=0:=by
    simpa [hi.1,hi.2] using hp
  have hm0:ev (T-A) (Ppoly r.p0 r.p1)*(-A+1-(T-A)*(T-A))=0:=by
    simpa [hi.1,hi.2] using hm
  obtain ⟨hpA,hpT,hpQ0,hpQ1⟩:=dropped_side r hr T A [1,1,1] (by decide) h4 hz0 hp0 hm0
  have hn:(-A)^4=0:=by
    calc (-A)^4=A^4:=by noncomm_ring
         _=0:=h4
  obtain ⟨hnA,hnT,hnQ0,hnQ1⟩:=dropped_side r hr T (-A) [1,1,1] (by decide) hn hz0
    (by simpa [sub_eq_add_neg] using hm0) (by simpa using hp0)
  have hmA:Mm*A=(-ev (T-A) aPoly)*Mm:=by
    simpa [Mm,sub_eq_add_neg,mul_neg,neg_mul] using congrArg Neg.neg hnA
  have hmT:Mm*T=ev (T-A) f0poly*Mm:=by simpa [Mm,sub_eq_add_neg] using hnT
  have hmQ0:Mm*ev ((T-A)*(T+A)) [1,1,1]=0:=by
    simpa [Mm,sub_eq_add_neg] using hnQ1
  have hmQ1:Mm*ev ((T+A)*(T-A)) [1,1,1]=0:=by
    simpa [Mm,sub_eq_add_neg] using hnQ0
  have hpZ:Mp*zz T A=0:=commutator_side Mp T A _ _ hpT hpA
    (ev_pair_comm (T+A) f0poly aPoly)
  have hmZ:Mm*zz T A=0:=commutator_side Mm T A _ _ hmT hmA (by
    rw [mul_neg,neg_mul,ev_pair_comm (T-A) f0poly aPoly])
  have hT:=stable_common Mp Mm T _ _ hpT hmT
  have hA:=stable_common Mp Mm A _ _ hpA hmA
  rw [eP,eM] at hT hA
  refine ⟨?_,hT,hA⟩
  refine ⟨h4,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      _= -(ev T (Ppoly 2 0)*(1-T*T)):=by rw [eval_split_quad_all];unfold m0;noncomm_ring
      _=0:=by rw [hz,neg_zero]
  · calc
      _=ev (T+A) (Ppoly 2 0)*(A+1-(T+A)*(T+A)):=by
        rw [eval_split_quad_all];unfold mp;noncomm_ring
      _=0:=hp
  · calc
      _=ev (T-A) (Ppoly 2 0)*(-A+1-(T-A)*(T-A)):=by
        rw [eval_split_quad_all];unfold mm;noncomm_ring
      _=0:=hm
  · simpa only [eP] using hpZ
  · simpa only [eM] using hmZ
  · change Mp * ev ((T-A)*(T+A)) [1,1,1] = 0 at hpQ0
    rw [eP,eval_side_two_all] at hpQ0;exact hpQ0
  · rw [eM,eval_side_two_all] at hmQ0;exact hmQ0
  · change Mp * ev ((T+A)*(T-A)) [1,1,1] = 0 at hpQ1
    rw [eP,eval_side_two_all] at hpQ1;exact hpQ1
  · rw [eM,eval_side_two_all] at hmQ1;exact hmQ1

end P036F3SplitUpper12
