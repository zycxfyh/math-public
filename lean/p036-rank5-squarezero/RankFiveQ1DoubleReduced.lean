import RankFiveQ1DoubleWord

noncomputable section
namespace RankFiveQ1DoubleWord
variable {R:Type*} [Ring R]

/-- Ten words, no generic normalizing engine. All hypotheses are
explicit ring relations proved in the central double-root algebra. -/
theorem fiveWords_from_reduced (A N C s:R)
    (hNN:N*N=0) (hA4:A*A*A*A=0)
    (hNA:N*A=C-A*N) (hNC:N*C=C*N)
    (hCA:C*A=-(s*C*N)) (hCA2:C*A*A=-(s*C*C))
    (hsA:Commute s A) (hsC:Commute s C)
    (hAC2:A*C*C=0) (hA3C:A*A*A*C=0)
    (hA2CN:A*A*C*N=0) (hA3N:A*A*A*N=0)
    (hC2N:C*C*N=0) : FiveWords A N := by
  have hNA2:N*A*A=C*A-A*C+A*A*N:=by
    calc
      _=(C-A*N)*A:=by rw [hNA]
      _=C*A-A*(N*A):=by noncomm_ring
      _=_:=by rw [hNA]; noncomm_ring
  have hNA3:N*A*A*A=C*A*A-A*C*A+A*A*C-A*A*A*N:=by
    calc
      _=(C*A-A*C+A*A*N)*A:=by rw [hNA2]
      _=C*A*A-A*C*A+A*(A*(N*A)):=by noncomm_ring
      _=_:=by rw [hNA]; noncomm_ring
  have hNAN:N*A*N=C*N:=by
    rw [hNA]
    calc
      _=C*N-A*(N*N):=by noncomm_ring
      _=C*N:=by rw [hNN,mul_zero,sub_zero]
  have hCAN:C*A*N=0:=by
    rw [hCA]
    calc
      _=-(s*C*(N*N)):=by noncomm_ring
      _=0:=by rw [hNN,mul_zero,neg_zero]
  have hNAAN:N*A*A*N=-(A*C*N):=by
    rw [hNA2]
    calc
      _=C*A*N-A*C*N+(A*A)*(N*N):=by noncomm_ring
      _=_:=by rw [hCAN,hNN,mul_zero,add_zero,zero_sub]
  have hACA2:A*(C*A*A)=0:=by
    rw [hCA2]
    calc
      _=-( (A*s)*(C*C)):=by noncomm_ring
      _=-(s*(A*C*C)):=by rw [←hsA.eq]; noncomm_ring
      _=0:=by rw [hAC2,mul_zero,neg_zero]
  have hA2CA:A*A*(C*A)=0:=by
    rw [hCA]
    calc
      _=-(A*(A*s)*C*N):=by noncomm_ring
      _=-(s*(A*A*C*N)):=by rw [←hsA.eq,←mul_assoc,←hsA.eq]; noncomm_ring
      _=0:=by rw [hA2CN,mul_zero,neg_zero]
  have hC2A:C*(C*A)=0:=by
    rw [hCA]
    calc
      _=-( (C*s)*C*N):=by noncomm_ring
      _=-(s*(C*C*N)):=by rw [←hsC.eq]; noncomm_ring
      _=0:=by rw [hC2N,mul_zero,neg_zero]
  have hCAC:C*A*C=0:=by
    rw [hCA]
    calc
      _=-(s*C*(N*C)):=by noncomm_ring
      _=-(s*(C*C*N)):=by rw [hNC]; noncomm_ring
      _=0:=by rw [hC2N,mul_zero,neg_zero]
  have hCA2N:C*A*A*N=0:=by rw [hCA2]; calc
    _=-(s*(C*C*N)):=by noncomm_ring
    _=0:=by rw [hC2N,mul_zero,neg_zero]
  have hACNA:A*C*N*A=0:=by
    calc
      _=A*C*(N*A):=by noncomm_ring
      _=A*C*(C-A*N):=by rw [hNA]
      _=A*C*C-A*(C*A*N):=by noncomm_ring
      _=0:=by rw [hAC2,hCAN,mul_zero,sub_zero]
  refine ⟨hNN,hA4,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      _=A*(N*A*A*A):=by noncomm_ring
      _=A*(C*A*A-A*C*A+A*A*C-A*A*A*N):=by rw [hNA3]
      _=A*(C*A*A)-A*A*(C*A)+A*A*A*C-(A*A*A*A)*N:=by noncomm_ring
      _=0:=by simp [hACA2,hA2CA,hA3C,hA4]
  · calc
      _=A*A*(N*A*A):=by noncomm_ring
      _=A*A*(C*A-A*C+A*A*N):=by rw [hNA2]
      _=A*A*(C*A)-A*A*A*C+(A*A*A*A)*N:=by noncomm_ring
      _=0:=by simp [hA2CA,hA3C,hA4]
  · calc
      _=(N*A*N)*A*A:=by noncomm_ring
      _=C*(N*A*A):=by rw [hNAN]; noncomm_ring
      _=C*(C*A-A*C+A*A*N):=by rw [hNA2]
      _=C*(C*A)-C*A*C+C*A*A*N:=by noncomm_ring
      _=0:=by rw [hC2A,hCAC,hCA2N,sub_zero,add_zero]
  · calc
      _=A*A*A*(N*A):=by noncomm_ring
      _=A*A*A*C-(A*A*A*A)*N:=by rw [hNA]; noncomm_ring
      _=0:=by simp [hA3C,hA4]
  · calc
      _=(N*A*A*N)*A:=by noncomm_ring
      _=-(A*C*N)*A:=by rw [hNAAN]
      _=-(A*C*N*A):=by noncomm_ring
      _=0:=by rw [hACNA,neg_zero]
  · calc
      _=A*(N*A*N)*A:=by noncomm_ring
      _=A*C*N*A:=by rw [hNAN]; noncomm_ring
      _=0:=hACNA
  · calc
      _=N*(A*A*A*N):=by noncomm_ring
      _=0:=by rw [hA3N,mul_zero]
  · calc
      _=A*(N*A*A*N):=by noncomm_ring
      _=-(A*A*C*N):=by rw [hNAAN]; noncomm_ring
      _=0:=by rw [hA2CN,neg_zero]
  · calc
      _=A*A*(N*A*N):=by noncomm_ring
      _=A*A*C*N:=by rw [hNAN]; noncomm_ring
      _=0:=hA2CN
  · calc
      _=(N*A*N)*A*N:=by noncomm_ring
      _=(C*N)*A*N:=by rw [hNAN]
      _=C*(N*A*N):=by noncomm_ring
      _=C*C*N:=by rw [hNAN]; noncomm_ring
      _=0:=hC2N

#print axioms fiveWords_from_reduced
end RankFiveQ1DoubleWord
