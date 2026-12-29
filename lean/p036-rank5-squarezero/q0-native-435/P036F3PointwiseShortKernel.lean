import P036F3PointwiseKernel
/- UNCOMPILED proposed improvement for the two p0=1, p1=±1 rows ONLY.
   Reuse the verified pair code; the stronger kernel relation S³=0 comes
   from both f(S) and f(-S)Z², not from a claim that the old raw row reduced
   modulo f. No old certified source is edited. -/
namespace P036F3PointwiseShort
open P036F3PointwiseCert P036F3PointwiseSound
variable {R:Type*}[Ring R][Algebra F R]

def Kshort : P := [2,0,0,1]
def cubePoly : P := [0,0,0,1]

-- These are only the fixed two repeated-root scalar cases.
theorem p1_square (p1:F)(hp:p1=1∨p1=2):p1*p1=1:=by
  rcases hp with h|h <;> rw [h] <;> decide

theorem repeated_f_eval (S:R)(p1:F)(hp:p1=1∨p1=2):
    ev S (fpoly 1 p1)=-(sc p1)*(S^3)-S^4:=by
  have h2:(2:F)=-1:=by decide
  rcases hp with h|h
  · subst p1
    have hf:eqP (fpoly 1 1) [0,0,0,2,2]=true:=by decide
    rw [ev_eqP S hf]
    simp [ev,sc,h2] <;> noncomm_ring
  · subst p1
    have hf:eqP (fpoly 1 2) [0,0,0,1,2]=true:=by decide
    rw [ev_eqP S hf]
    simp [ev,sc,h2] <;> noncomm_ring

theorem opposite_f_forces_cube (S Z:R)(p1:F)(hp:p1=1∨p1=2)
    (ha:Z*S=(-S)*Z)(hz:Z*Z=-(S*S))(hf:ev S (fpoly 1 p1)=0):
    S^3=0:=by
  let a:R:=sc p1
  have ha2:a*a=1:=by
    change (algebraMap F R) p1*(algebraMap F R) p1=1
    rw [←map_mul,p1_square p1 hp,map_one]
  have h4:S^4=-(a*S^3):=by
    have hh:=hf
    rw [repeated_f_eval S p1 hp,neg_mul] at hh
    change -(a*S^3)-S^4=0 at hh
    exact (sub_eq_zero.mp hh).symm
  have hOpp:ev (-S) (fpoly 1 p1)*Z=0:=by
    rw [←anticommuting_move S Z ha,hf,mul_zero]
  have hOpp':(a*S^3-S^4)*Z=0:=by
    have he:ev (-S) (fpoly 1 p1)=a*S^3-S^4:=by
      rw [repeated_f_eval (-S) p1 hp]
      change -a*(-S)^3-(-S)^4=a*S^3-S^4
      noncomm_ring
    rw [he] at hOpp
    exact hOpp
  have hOpp2:(a*S^3-S^4)*(-(S*S))=0:=by
    rw [←hz,←mul_assoc,hOpp',zero_mul]
  have h5:S^5=S^3:=by
    calc
      S^5=S^4*S:=pow_succ S 4
      _= -(a*S^3)*S:=by rw [h4]
      _= -(a*S^4):=by noncomm_ring
      _= a*a*S^3:=by rw [h4]; noncomm_ring
      _= _:=by rw [ha2,one_mul]
  have h6:S^6=S^4:=by
    calc S^6=S^5*S:=pow_succ S 5
         _=S^3*S:=by rw [h5]
         _=S^4:=(pow_succ S 3).symm
  have hM:-a*S^5+S^6=0:=by
    calc -a*S^5+S^6=(a*S^3-S^4)*(-(S*S)):=by noncomm_ring
         _=0:=hOpp2
  rw [h5,h6,h4] at hM
  have hTwo:(2:R)*(a*S^3)=0:=by
    calc (2:R)*(a*S^3)=-(-a*S^3+ -(a*S^3)):=by noncomm_ring
         _=0:=by rw [hM,neg_zero]
  rw [two_eq_neg_one R,neg_one_mul,neg_eq_zero] at hTwo
  calc S^3=(a*a)*S^3:=by rw [ha2,one_mul]
       _=a*(a*S^3):=by rw [mul_assoc]
       _=0:=by rw [hTwo,mul_zero]

-- No search for a new annihilator: the candidate Kshort is already
-- obtained by the cubic nilpotence argument. Literal two small pair
-- remainders are divisible by X³, verified by ordinary decide.
theorem shortened_pair_div (p1:F)(hp:p1=1∨p1=2):
    let k:=pairComp 0 Kshort (BP 1 p1)
    eqP k.1 (mul cubePoly (k.1.drop 3))=true ∧
      eqP k.2 (mul cubePoly (k.2.drop 3))=true:=by
  rcases hp with h|h <;> rw [h] <;> decide

theorem kernel_short_both (p1:F)(hp:p1=1∨p1=2)(T A:R)
    (hplus:ev (T+A) (Ppoly 1 p1)=0)
    (hminus:ev (T-A) (Ppoly 1 p1)=0)
    (hzero:ev T (Ppoly 1 p1)*(1-T*T)=0):
    ev ((T-A)*(T+A)) Kshort=0 ∧ ev ((T+A)*(T-A)) Kshort=0:=by
  let S:R:=sc p1-T
  obtain ⟨ha,hz,hf,hpos,hneg⟩:=kernel_pair_identities 1 p1 T A hplus hminus hzero
  have hδ:p1*p1-1=0:=by rw [p1_square p1 hp,sub_self]
  change A*A=sc (p1*p1-1)-S*S at hz
  rw [hδ] at hz
  have hz0:A*A=-(S*S):=by simpa [sc] using hz
  have hc:=opposite_f_forces_cube S A p1 hp ha hz0 hf
  have hcp:ev S cubePoly=0:=by
    simpa [cubePoly,ev,pow_succ,pow_two,mul_assoc] using hc
  obtain ⟨h0,h1⟩:=shortened_pair_div p1 hp
  let k:=pairComp 0 Kshort (BP 1 p1)
  have hpos0:=pair_certificate S A 0 ha hz Kshort (BP 1 p1) cubePoly
    (k.1.drop 3) (k.2.drop 3) hcp h0 h1
  have ha' : (-A)*S=(-S)*(-A):=by
    rw [neg_mul,mul_neg,ha]
  have hz' : (-A)*(-A)=sc 0-S*S:=by rw [neg_mul_neg,hz]
  have hneg0:=pair_certificate S (-A) 0 ha' hz' Kshort (BP 1 p1) cubePoly
    (k.1.drop 3) (k.2.drop 3) hcp h0 h1
  rw [hpos] at hpos0
  rw [hneg] at hneg0
  exact ⟨hpos0,hneg0⟩

end P036F3PointwiseShort
