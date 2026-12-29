import P036F3PointwiseShortLift
/- New candidate: remove an extraneous zero factor using actual nilpotence.
   No injectivity/invertibility assumption on either two-step operator. -/
namespace P036F3PointwiseNil
open P036F3PointwiseCert P036F3PointwiseSound P036F3PointwiseShort
variable {R : Type*} [Ring R] [Algebra F R]

theorem inter_pow_four (M X Y : R)(h:M*X=Y*M):M*X^4=Y^4*M:=by
  have h2:=inter_mul M X Y X Y h h
  have h4:=inter_mul M (X*X) (Y*Y) (X*X) (Y*Y) h2 h2
  convert h4 using 1 <;> noncomm_ring

theorem nil_side_transport (r:Row)(T A:R)(hA:A^4=0)
    (ha:ev (T+A) (Ppoly r.p0 r.p1)*A=ev (T+A) aPoly*ev (T+A) (Ppoly r.p0 r.p1))
    (ht:ev (T+A) (Ppoly r.p0 r.p1)*T=ev (T+A) f0poly*ev (T+A) (Ppoly r.p0 r.p1)):
    let M:=ev (T+A) (Ppoly r.p0 r.p1)
    M*(((T-A)*(T+A))-1)^4=0 ∧ M*(((T+A)*(T-A))-1)^4=0:=by
  let X:=T+A
  let M:=ev X (Ppoly r.p0 r.p1)
  let C:=X*X-1
  let Z:=X*X+X-1
  have hMX:M*X=X*M:=(ev_self_comm X _).symm
  have hMA:M*A=C*M:=by simpa [M,X,C,evalAP] using ha
  have hMT:M*T=(1+X-X*X)*M:=by simpa [M,X,evalF0] using ht
  have hC:C^4*M=0:=by rw [←inter_pow_four M A C hMA,hA,mul_zero]
  have hME:M*(T-A)=Z*M:=by
    have hh:=inter_sub M T (1+X-X*X) A C hMT hMA
    have h2:(2:R)=-1:=two_eq_neg_one R
    have he:1+X-X*X-C=Z:=by
      dsimp [C,Z]
      symm
      calc
        X*X+X-1 = X + (2:R) - (2:R)*(X*X) := by rw [h2,neg_one_mul]; abel
        _ = 1+X-X*X-(X*X-1) := by noncomm_ring <;> norm_num [two_nsmul] <;> abel
    rw [he] at hh
    exact hh
  have hZX:Z*X=X*Z:=by dsimp [Z];noncomm_ring
  have hB0:M*((T-A)*(T+A))=(X*Z)*M:=by
    change M*((T-A)*X)=_
    rw [←hZX]
    exact inter_mul M (T-A) Z X X hME hMX
  have hB1:M*((T+A)*(T-A))=(X*Z)*M:=inter_mul M X X (T-A) Z hMX hME
  have hC4:(X*Z-1)^4*M=0:=by
    have hf:X*Z-1=(X+1)*C:=by dsimp [Z,C];noncomm_ring
    have hcomm:Commute (X+1) C:=by
      change (X+1)*C=C*(X+1)
      dsimp [C];noncomm_ring
    rw [hf,hcomm.mul_pow,mul_assoc,hC,mul_zero]
  constructor
  · rw [inter_pow_four M _ _ (inter_sub M _ _ 1 1 hB0 (inter_one M)),hC4]
  · rw [inter_pow_four M _ _ (inter_sub M _ _ 1 1 hB1 (inter_one M)),hC4]

theorem drop_zero_factor (M B:R)(q:P)(hNil:M*(B-1)^4=0)
    (hQ:M*ev B (0::q)=0):M*ev B q=0:=by
  let Y:=M*ev B q
  have hQB:ev B q*B=B*ev B q:=(ev_self_comm B q).symm
  have hYB:Y*B=0:=by
    change (M*ev B q)*B=0
    rw [mul_assoc,hQB]
    simpa [ev,sc] using hQ
  have hYstep:Y*(B-1)=-Y:=by rw [mul_sub,hYB,mul_one,zero_sub]
  have hcomm:Commute (ev B q) (B-1):=by
    change ev B q*(B-1)=(B-1)*ev B q
    rw [mul_sub,sub_mul,hQB,mul_one,one_mul]
  have hY4:Y*(B-1)^4=0:=by
    change (M*ev B q)*(B-1)^4=0
    rw [mul_assoc,(hcomm.pow_right 4).eq,←mul_assoc,hNil,zero_mul]
  have hPow:Y*(B-1)^4=Y:=by
    have h2:Y*(B-1)^2=Y:=by rw [pow_two,←mul_assoc,hYstep,neg_mul,hYstep,neg_neg]
    calc
      _=Y*((B-1)^2*(B-1)^2):=by noncomm_ring
      _=Y:=by rw [←mul_assoc,h2,h2]
  exact hPow.symm.trans hY4

#print axioms nil_side_transport
#print axioms drop_zero_factor
end P036F3PointwiseNil
