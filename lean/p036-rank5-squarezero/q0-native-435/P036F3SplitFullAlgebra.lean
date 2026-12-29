import P036F3PointwiseNilOriginal
/- UNCOMPILED full common-kernel split row: pure operator identities.
   No finite-dimension or Jordan normal-form assumption. -/
namespace P036F3SplitFull
open P036F3PointwiseCert P036F3PointwiseSound
variable {R:Type*}[Ring R][Algebra F R]

theorem split_operator_powers (T A:R)
    (hTT:T*T+A*A=1)(hanti:T*A+A*T=0)(h4:A^4=0):
    (T*T-1)^3=0 ∧ (T*T-1)^4=0 ∧
    ((T-A)*(T+A)-1)^3=T*A^3 ∧ ((T-A)*(T+A)-1)^4=0 ∧
    ((T+A)*(T-A)-1)^3= -(T*A^3) ∧ ((T+A)*(T-A)-1)^4=0 ∧
    (T*A^3)*T= -A^3 ∧ (T*A^3)*A=0 ∧
    T*((T-1)*A^3)= -((T-1)*A^3) ∧ A*((T-1)*A^3)=0:=by
  let U:=A*A
  let Z:=T*A
  have hAT:A*T=-(T*A):=by
    calc _=(T*A+A*T)-T*A:=by abel
         _=_:=by rw [hanti,zero_sub]
  have hT:T*T=1-U:=by
    calc T*T=(T*T+A*A)-A*A:=by abel
         _=_:=by rw [hTT]
  have hUU:U*U=0:=by
    calc _=A^4:=by dsimp [U];noncomm_ring
         _=0:=h4
  have hUT:U*T=T*U:=by
    dsimp [U]
    calc _=A*(A*T):=by noncomm_ring
         _=A*(-(T*A)):=by rw [hAT]
         _= -(A*T)*A:=by noncomm_ring
         _=_:=by rw [hAT];noncomm_ring
  have hUZ:U*Z=Z*U:=by
    calc _=(U*T)*A:=by dsimp [Z];noncomm_ring
         _=T*U*A:=by rw [hUT]
         _=_:=by dsimp [U,Z];noncomm_ring
  have hZZ:Z*Z= -U:=by
    calc _=T*(A*T)*A:=by dsimp [Z];noncomm_ring
         _= -(T*T)*U:=by rw [hAT];dsimp [U];noncomm_ring
         _= -U+U*U:=by rw [hT];noncomm_ring
         _=_:=by rw [hUU,add_zero]
  have hUZ3:U*Z=T*A^3:=by
    calc _=(U*T)*A:=by dsimp [Z];noncomm_ring
         _=T*U*A:=by rw [hUT]
         _=_:=by dsimp [U];noncomm_ring
  have hB0:T*T-1= -U:=by rw [hT];abel
  have hB1:(T-A)*(T+A)-1=U-Z:=by
    calc _=T*T-U+Z-A*T-1:=by dsimp [U,Z];noncomm_ring
         _= -(2:R)*U+(2:R)*Z:=by rw [hT,hAT];change _= _;noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_neg,one_mul,neg_one_mul];abel
  have hB2:(T+A)*(T-A)-1=U+Z:=by
    calc _=T*T-U-Z+A*T-1:=by dsimp [U,Z];noncomm_ring
         _= -(2:R)*U-(2:R)*Z:=by rw [hT,hAT];change _= _;noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_neg,one_mul,neg_one_mul];abel
  have hSq1:(U-Z)^2= -U+U*Z:=by
    calc _=U*U-U*Z-Z*U+Z*Z:=by noncomm_ring
         _= -(2:R)*(U*Z)-U:=by rw [hUU,←hUZ,hZZ];noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_neg,one_mul];abel
  have hSq2:(U+Z)^2= -U-U*Z:=by
    calc _=U*U+U*Z+Z*U+Z*Z:=by noncomm_ring
         _=(2:R)*(U*Z)-U:=by rw [hUU,←hUZ,hZZ];noncomm_ring
         _=_:=by rw [two_eq_neg_one R,neg_one_mul];abel
  have hUZU:(U*Z)*U=0:=by
    calc _=U*(Z*U):=by noncomm_ring
         _=(U*U)*Z:=by rw [←hUZ];noncomm_ring
         _=0:=by rw [hUU,zero_mul]
  have hUZZ:(U*Z)*Z=0:=by
    rw [mul_assoc,hZZ,mul_neg,hUU,neg_zero]
  have hCube1:(U-Z)^3=U*Z:=by
    rw [pow_succ,hSq1]
    calc _= -(U*U)+U*Z+(U*Z)*U-(U*Z)*Z:=by noncomm_ring
         _=_:=by rw [hUU,hUZU,hUZZ];abel
  have hCube2:(U+Z)^3= -(U*Z):=by
    rw [pow_succ,hSq2]
    calc _= -(U*U)-U*Z-(U*Z)*U-(U*Z)*Z:=by noncomm_ring
         _=_:=by rw [hUU,hUZU,hUZZ];abel
  have hZero1:(U-Z)^4=0:=by
    rw [pow_succ,hCube1,mul_sub,hUZU,hUZZ,sub_zero]
  have hZero2:(U+Z)^4=0:=by
    rw [pow_succ,hCube2,neg_mul,mul_add,hUZU,hUZZ,zero_add,neg_zero]
  have h0pow:(-U)^2=0:=by rw [pow_two,neg_mul_neg,hUU]
  have h0three:(-U)^3=0:=by rw [pow_succ,h0pow,zero_mul]
  have h0four:(-U)^4=0:=by rw [pow_succ,h0three,zero_mul]
  have hA3T:A^3*T= -(T*A^3):=by
    calc _=U*(A*T):=by dsimp [U];noncomm_ring
         _= -(U*T)*A:=by rw [hAT];noncomm_ring
         _=_:=by rw [hUT];dsimp [U];noncomm_ring
  have hA5:A^5=0:=by rw [pow_succ,h4,zero_mul]
  have hTT3:(T*T)*A^3=A^3:=by
    rw [hT,sub_mul,one_mul]
    have h:U*A^3=A^5:=by dsimp [U];noncomm_ring
    rw [h,hA5,sub_zero]
  have hLT:(T*A^3)*T= -A^3:=by rw [mul_assoc,hA3T,mul_neg,←mul_assoc,hTT3]
  have hLA:(T*A^3)*A=0:=by rw [mul_assoc,←pow_succ,h4,mul_zero]
  have hTz:T*((T-1)*A^3)= -((T-1)*A^3):=by
    calc _=(T*T)*A^3-T*A^3:=by noncomm_ring
         _=_:=by rw [hTT3];noncomm_ring
  have hAz:A*((T-1)*A^3)=0:=by
    calc _=(A*T)*A^3-A^4:=by noncomm_ring
         _= -(T*A^4)-A^4:=by rw [hAT];noncomm_ring
         _=0:=by rw [h4,mul_zero,neg_zero,sub_zero]
  exact ⟨by rw [hB0,h0three],by rw [hB0,h0four],by rw [hB1,hCube1,hUZ3],
    by rw [hB1,hZero1],by rw [hB2,hCube2,hUZ3],
    by rw [hB2,hZero2],hLT,hLA,hTz,hAz⟩
end P036F3SplitFull
