import RankFiveQ1DoubleReduced
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankFiveQ1DoubleWord
variable {R:Type*} [Ring R]

/-- Scalar-cancellation inputs are supplied by algebraMap from the
actual field; this ring lemma is the noncommutative core. S and D
represent s=4b−2ε−1 and d_s=4b−2; H is inverse of two. -/
theorem reduced_from_coefficients (A N C S D H:R)
    (hNN:N*N=0) (hA4:A*A*A*A=0) (hC:C=N*A+A*N)
    (hCA:C*A=-(S*C*N))
    (hIII:A*A*A+S*A*A*N-S*D*C*N+2*C*C=0)
    (hIV:2*A*A*C-2*S*C*C+D*A*A*A=0)
    (hH:H*2=1)
    (sA:Commute S A) (sN:Commute S N) (sC:Commute S C)
    (dA:Commute D A) (dN:Commute D N) (dC:Commute D C)
    (hA:Commute H A) (hN:Commute H N) (hC':Commute H C)
    (hS:Commute H S) (hD:Commute H D)
    (cancel2:∀x:R,2*x=0→x=0) (cancel4:∀x:R,4*x=0→x=0)
    (cancelD:D≠0→∀x:R,D*x=0→x=0)
    (cancelDH:D≠0→∀x:R,D*H*x=0→x=0)
    (cancelS:D≠0→∀x:R,S*x=0→x=0) :
    FiveWords A N := by
  have hNA:N*A=C-A*N:=by rw [hC]; noncomm_ring
  have hNC:N*C=C*N:=by
    rw [hC]
    calc
      _=(N*N)*A+N*A*N:=by noncomm_ring
      _=N*A*N+A*(N*N):=by rw [hNN,zero_mul,mul_zero,zero_add,add_zero]
      _=_:=by noncomm_ring
  have hCAN:C*A*N=0:=by
    rw [hCA]
    calc
      _=-(S*C*(N*N)):=by noncomm_ring
      _=0:=by rw [hNN,mul_zero,neg_zero]
  have hCNA:C*N*A=C*C:=by
    calc
      _=C*(N*A+A*N)-C*A*N:=by noncomm_ring
      _=C*C:=by rw [←hC,hCAN,sub_zero]
  have hCA2:C*A*A=-(S*C*C):=by
    rw [hCA]
    calc
      _=-(S*(C*N*A)):=by noncomm_ring
      _=_:=by rw [hCNA]; simp [mul_assoc]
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
  have hIVhalf:A*A*C=S*C*C-D*H*A*A*A:=by
    have hh:=congrArg (fun x:R=>H*x) hIV
    have he:H*(2*A*A*C-2*S*C*C+D*A*A*A)=
        A*A*C-S*C*C+D*H*A*A*A := by
      calc
        _=(H*2)*A*A*C-(H*2)*S*C*C+(H*D)*A*A*A:=by noncomm_ring
        _=_:=by rw [hH,hD.eq]; simp
    rw [he,mul_zero] at hh
    calc
      _=(A*A*C-S*C*C+D*H*A*A*A)+S*C*C-D*H*A*A*A:=by noncomm_ring
      _=_:=by rw [hh,zero_add]
  have hA3N:A*A*A*N=-(2*C*C*N):=by
    have hh:=congrArg (fun x:R=>x*N) hIII
    have he:(A*A*A+S*A*A*N-S*D*C*N+2*C*C)*N=
        A*A*A*N+2*C*C*N:=by
      calc
        _=A*A*A*N+S*A*A*(N*N)-S*D*C*(N*N)+2*C*C*N:=by noncomm_ring
        _=_:=by rw [hNN,mul_zero,mul_zero,add_zero,sub_zero]
    rw [he,zero_mul] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hNA3':N*A*A*A=S*A*C*N-D*H*A*A*A-A*A*A*N:=by
    calc
      _=C*A*A-A*(C*A)+A*A*C-A*A*A*N:=by rw [hNA3]; noncomm_ring
      _=-(S*C*C)-A*(-(S*C*N))+(S*C*C-D*H*A*A*A)-A*A*A*N:=by rw [hCA2,hCA,hIVhalf]
      _=-(S*C*C)+(A*S)*C*N+(S*C*C-D*H*A*A*A)-A*A*A*N:=by noncomm_ring
      _=_:=by rw [←sA.eq]; noncomm_ring
  have hNA2N:N*A*A*N=-(A*C*N):=by
    rw [hNA2]
    calc
      _=C*A*N-A*C*N+A*A*(N*N):=by noncomm_ring
      _=_:=by rw [hCAN,hNN,mul_zero,add_zero,zero_sub]
  have hcombo:-(D*H*A*A*A)+4*C*C*N=0:=by
    have hh:=congrArg (fun x:R=>N*x) hIII
    have he:N*(A*A*A+S*A*A*N-S*D*C*N+2*C*C)=
        -(D*H*A*A*A)-A*A*A*N+2*C*C*N:=by
      calc
        _=N*A*A*A+S*(N*A*A*N)-S*D*(N*C*N)+2*(N*C*C):=by
          calc
            _=N*A*A*A+(N*S)*A*A*N-(N*S)*D*C*N+2*(N*C*C):=by noncomm_ring
            _=N*A*A*A+S*(N*A*A*N)-S*(N*D)*C*N+2*(N*C*C):=by rw [←sN.eq]; noncomm_ring
            _=_:=by rw [←dN.eq]; noncomm_ring
        _=_:=by
          rw [hNA3',hNA2N]
          have hz:N*C*N=0:=by rw [hNC]; calc
            _=C*(N*N):=by noncomm_ring
            _=0:=by rw [hNN,mul_zero]
          have he':N*C*C=C*C*N:=by rw [hNC]; calc
            _=C*(N*C):=by noncomm_ring
            _=_:=by rw [hNC]; noncomm_ring
          rw [hz,he']
          noncomm_ring
    rw [he,mul_zero,hA3N] at hh
    calc
      _=-(D*H*A*A*A)-(-(2*C*C*N))+2*C*C*N:=by noncomm_ring
      _=0:=hh
  have hDC2N:D*(C*C*N)=0:=by
    have hh:=congrArg (fun x:R=>x*N) hcombo
    have he:(-(D*H*A*A*A)+4*C*C*N)*N=D*C*C*N:=by
      calc
        _=-(D*H*(A*A*A*N))+4*C*C*(N*N):=by noncomm_ring
        _=D*(H*2)*C*C*N:=by rw [hA3N,hNN]; noncomm_ring
        _=_:=by rw [hH,mul_one]
    rw [he,zero_mul] at hh
    simpa [mul_assoc] using hh
  have hC2N:C*C*N=0:=by
    by_cases hd:D=0
    · apply cancel4
      simpa [hd,mul_assoc] using hcombo
    · exact cancelD hd _ hDC2N
  have hA3N0:A*A*A*N=0:=by
    calc
      _=-(2*(C*C*N)):=by rw [hA3N]; noncomm_ring
      _=0:=by simp [hC2N]
  have hA2CN:A*A*C*N=0:=by
    rw [hIVhalf]
    calc
      _=S*(C*C*N)-D*H*(A*A*A*N):=by noncomm_ring
      _=0:=by rw [hC2N,hA3N0,mul_zero,mul_zero,sub_zero]
  have hA3C:A*A*A*C=S*(A*C*C):=by
    calc
      _=A*(A*A*C):=by noncomm_ring
      _=A*(S*C*C-D*H*A*A*A):=by rw [hIVhalf]
      _=S*(A*C*C)-D*H*(A*A*A*A):=by
        calc
          _=(A*S)*C*C-(A*D)*H*A*A*A:=by noncomm_ring
          _=S*(A*C*C)-D*(A*H)*A*A*A:=by rw [←sA.eq,←dA.eq]; noncomm_ring
          _=_:=by rw [←hA.eq]; noncomm_ring
      _=_:=by rw [hA4,mul_zero,sub_zero]
  have hAC2:A*C*C=0:=by
    by_cases hd:D=0
    · have hh:=congrArg (fun x:R=>A*x) hIII
      apply cancel2
      have he:A*(A*A*A+S*A*A*N-S*D*C*N+2*C*C)=2*(A*C*C):=by
        rw [hd]
        calc
          _=A*A*A*A+(A*S)*A*A*N+2*(A*C*C):=by noncomm_ring
          _=A*A*A*A+S*(A*A*A*N)+2*(A*C*C):=by rw [←sA.eq]; noncomm_ring
          _=_:=by simp [hA4,hA3N0]
      rw [he,mul_zero] at hh
      exact hh
    · have hA3:A*A*A=0:=by
        apply cancelDH hd
        have hh : -(D*H*A*A*A)=0:=by
          have h4:4*C*C*N=0:=by calc
            _=4*(C*C*N):=by noncomm_ring
            _=0:=by simp [hC2N]
          simpa [h4] using hcombo
        simpa [mul_assoc] using neg_eq_zero.mp hh
      have hh:=hA3C
      rw [hA3,zero_mul] at hh
      exact cancelS hd _ hh.symm
  have hA3C0:A*A*A*C=0:=by rw [hA3C,hAC2,mul_zero]
  exact fiveWords_from_reduced A N C S hNN hA4 hNA hNC hCA hCA2 sA sC
    hAC2 hA3C0 hA2CN hA3N0 hC2N

#print axioms reduced_from_coefficients
end RankFiveQ1DoubleWord
