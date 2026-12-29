import P036F3PointwiseNilOriginal
/- UNCOMPILED. Three irreducible quadratic rows over F3. The only new
   algebraic dividend is actual A^4 restricted to the common kernel. -/
namespace P036F3Irreducible
open P036F3PointwiseCert P036F3PointwiseSound
variable {R:Type*}[Ring R][Algebra F R]
def IsIrrRow (p0 p1:F):Prop:=
  (p0=1∧p1=0)∨(p0=2∧(p1=1∨p1=2))
instance (p0 p1:F):Decidable (IsIrrRow p0 p1):=by unfold IsIrrRow;infer_instance

theorem irr_kernel_nil (p0 p1:F)(hi:IsIrrRow p0 p1)(T A:R)
    (hp:ev (T+A) (Ppoly p0 p1)=0)
    (hm:ev (T-A) (Ppoly p0 p1)=0)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)(h4:A^4=0):
    let S:= (sc p1:R)-T
    A*S=(-S)*A ∧ A*A=0 ∧ S*S= -1:=by
  let C:R:=sc p1
  let S:=C-T
  let n:=1+S*S
  obtain ⟨ha,hAA,_,_,_⟩:=kernel_pair_identities p0 p1 T A hp hm hzero
  have hδ:p1*p1-p0=2:=by
    rcases hi with ⟨h0,h1⟩|⟨h0,h1⟩
    · rw [h0,h1];decide
    · rcases h1 with h|h <;> rw [h0,h] <;> decide
  have hsc:(sc (2:F):R)= -1:=by
    rw [show (2:F)=-1 from by decide];simp [sc]
  change A*A=sc (p1*p1-p0)-S*S at hAA
  rw [hδ,hsc] at hAA
  have hn:n= -(A*A):=by rw [hAA];dsimp [n];abel
  have hnn:n*n=0:=by
    rw [hn]
    calc (-(A*A))*(-(A*A))=A^4:=by noncomm_ring
         _=0:=h4
  obtain ⟨_,hquad⟩:=kernel_relations p0 p1 T A hp hm
  have hP:ev T (Ppoly p0 p1)=n:=by
    rw [eval_quad,hn]
    apply eq_neg_of_add_eq_zero_left
    simpa [add_assoc,add_comm,add_left_comm,C] using hquad
  rw [hP] at hzero
  have hSS:S*S=n-1:=by dsimp [n];abel
  have hns:n*(S*S)= -n:=by rw [hSS,mul_sub,hnn,mul_one,zero_sub]
  have hT:T=C-S:=by dsimp [S];abel
  have hscComm:C*S=S*C:=(scalar_move p1 S).symm
  have hz:n*(1-S*S)=0:=by
    rcases hi with ⟨h0,h1⟩|⟨h0,h1⟩
    · have hC:C=0:=by simp [C,h1,sc]
      have ht:T= -S:=by rw [hT,hC,zero_sub]
      simpa only [ht,neg_mul_neg] using hzero
    · have hc2:C*C=1:=by
        change (algebraMap F R) p1*(algebraMap F R) p1=1
        rw [←map_mul,show p1*p1=1 from by rcases h1 with h|h <;> rw [h] <;> decide,map_one]
      have hTT:T*T=1+C*S+S*S:=by
        calc T*T=(C-S)*(C-S):=by rw [hT]
             _=C*C-C*S-S*C+S*S:=by noncomm_ring
             _=C*C-(2:R)*(C*S)+S*S:=by rw [←hscComm];noncomm_ring
             _=_:=by rw [hc2,two_eq_neg_one R,neg_one_mul,sub_neg_eq_add]
      have hNCS:n*(1-C*S)=0:=by
        calc _=n*(1-T*T)+(n*(S*S)+n):=by rw [hTT];noncomm_ring
             _=0:=by rw [hzero,hns,neg_add_cancel,add_zero]
      have hCS2:(C*S)*(C*S)=S*S:=by
        calc _=C*(S*C)*S:=by noncomm_ring
             _=C*(C*S)*S:=by rw [←hscComm]
             _=(C*C)*(S*S):=by noncomm_ring
             _=_:=by rw [hc2,one_mul]
      calc
        n*(1-S*S)=(n*(1-C*S))*(1+C*S):=by
          rw [mul_assoc]
          congr 1
          calc _=1-(C*S)*(C*S):=by rw [hCS2]
               _=_:=by noncomm_ring
        _=0:=by rw [hNCS,zero_mul]
  rw [mul_sub,mul_one,hns,sub_neg_eq_add] at hz
  have htwo:(2:R)*n=0:=by simpa [two_mul] using hz
  rw [two_eq_neg_one R,neg_one_mul,neg_eq_zero] at htwo
  have ha0:A*A=0:=by rw [←neg_eq_zero,←hn,htwo]
  have hs0:S*S= -1:=by rw [hSS,htwo,zero_sub]
  exact ⟨ha,ha0,hs0⟩

def Ksmall (p0:F):P:=if p0=1 then [1,2,1] else [1,0,1]

theorem irr_kernel_small (p0 p1:F)(hi:IsIrrRow p0 p1)(T A:R)
    (hp:ev (T+A) (Ppoly p0 p1)=0)
    (hm:ev (T-A) (Ppoly p0 p1)=0)
    (hzero:ev T (Ppoly p0 p1)*(1-T*T)=0)(h4:A^4=0):
    ev ((T-A)*(T+A)) (Ksmall p0)=0 ∧
      ev ((T+A)*(T-A)) (Ksmall p0)=0:=by
  let C:R:=sc p1
  let S:=C-T
  obtain ⟨ha,ha0,hs0⟩:=irr_kernel_nil p0 p1 hi T A hp hm hzero h4
  have hT:T=C-S:=by dsimp [S];abel
  have hAC:A*C=C*A:=scalar_move p1 A
  have hSC:S*C=C*S:=scalar_move p1 S
  have hAnti:A*S= -(S*A):=by
    change A*S=(-S)*A at ha
    rw [ha,neg_mul]
  have hcross:T*A-A*T=S*A:=by
    rw [hT,mul_sub,sub_mul,hAC,hAnti]
    calc _= -(2:R)*(S*A):=by noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_neg,one_mul]
  have hSA:(S*A)*(S*A)=0:=by
    calc _=S*(A*S)*A:=by noncomm_ring
         _= -(S*S)*(A*A):=by rw [hAnti];noncomm_ring
         _=0:=by rw [ha0,mul_zero]
  have hb1:(T-A)*(T+A)=T*T+S*A:=by
    calc _=T*T-A*A+(T*A-A*T):=by noncomm_ring
         _=_:=by rw [ha0,sub_zero,hcross]
  have hb2:(T+A)*(T-A)=T*T-S*A:=by
    calc _=T*T-A*A-(T*A-A*T):=by noncomm_ring
         _=_:=by rw [ha0,sub_zero,hcross]
  rcases hi with ⟨h0,h1⟩|⟨h0,h1⟩
  · have hC:C=0:=by simp [C,h1,sc]
    have ht:T= -S:=by rw [hT,hC,zero_sub]
    have hTT:T*T= -1:=by rw [ht,neg_mul_neg,hs0]
    have hbpoly (B:R):ev B (Ksmall 1)=(B+1)^2:=by
      simp [Ksmall,ev,sc,show (2:F)= -1 by decide] 
      rw [←two_eq_neg_one R];noncomm_ring
    rw [h0,hb1,hb2,hTT,hbpoly,hbpoly]
    constructor
    · calc _=(S*A)*(S*A):=by noncomm_ring
           _=0:=hSA
    · calc _=(S*A)*(S*A):=by noncomm_ring
           _=0:=hSA
  · have hc2:C*C=1:=by
      change (algebraMap F R) p1*(algebraMap F R) p1=1
      rw [←map_mul,show p1*p1=1 from by rcases h1 with h|h <;> rw [h] <;> decide,map_one]
    have hTT:T*T=C*S:=by
      calc _=(C-S)*(C-S):=by rw [hT]
           _=C*C-C*S-S*C+S*S:=by noncomm_ring
           _=C*C-(2:R)*(C*S)+S*S:=by rw [hSC];noncomm_ring
           _=_:=by rw [hc2,hs0,two_eq_neg_one R,neg_one_mul,sub_neg_eq_add];abel
    have hCS:(C*S)*(C*S)= -1:=by
      calc
        _=C*(S*C)*S:=by noncomm_ring
        _=C*(C*S)*S:=by rw [hSC]
        _=(C*C)*(S*S):=by noncomm_ring
        _=_:=by rw [hc2,hs0,one_mul]
    have hmix:(C*S)*(S*A)+(S*A)*(C*S)=0:=by
      calc _=C*(S*S)*A+S*(A*C)*S:=by noncomm_ring
           _=C*(S*S)*A+C*S*(A*S):=by rw [hAC,←mul_assoc S C A,hSC];noncomm_ring
           _=0:=by rw [hAnti];noncomm_ring
    have hp2:(C*S+S*A)^2= -1:=by
      calc _=(C*S)*(C*S)+(S*A)*(S*A)+((C*S)*(S*A)+(S*A)*(C*S)):=by noncomm_ring
           _=_:=by rw [hCS,hSA,hmix,add_zero,add_zero]
    have hm2:(C*S-S*A)^2= -1:=by
      calc _=(C*S)*(C*S)+(S*A)*(S*A)-((C*S)*(S*A)+(S*A)*(C*S)):=by noncomm_ring
           _=_:=by rw [hCS,hSA,hmix,add_zero,sub_zero]
    have hpoly (B:R):ev B (Ksmall 2)=B^2+1:=by
      have hn:(2:F)≠1:=by decide
      simp [Ksmall,hn,ev,sc,pow_two] <;> abel
    rw [h0,hb1,hb2,hTT,hpoly,hpoly,hp2,hm2]
    simp

end P036F3Irreducible
