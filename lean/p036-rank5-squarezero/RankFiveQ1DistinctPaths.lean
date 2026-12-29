import RankFiveQ1DistinctDiagonal
import RankFiveQ1DoubleWord

noncomputable section
namespace RankFiveQ1DistinctPaths
variable {R:Type*} [Ring R]

/-- In a two-block decomposition, two consecutive A's through the
same middle projector are killed by diagonal-square and wrong-turn
zero. Only alternating three-projector patterns remain. -/
theorem alternating_gate (A P Q U V:R)
    (hPQ:P+Q=1) (hA4:A*A*A*A=0)
    (hP:A*P*A=V*A) (hQ:A*Q*A=U*A)
    (hVV:V*V=0) (hUU:U*U=0)
    (hPV:P*V=0) (hPU:P*U=U) :
    ∀i j k:Bool,
      A*(if i then P else Q)*A*(if j then P else Q)*A*(if k then P else Q)*A=0 := by
  have hSel (i:Bool):A*(if i then P else Q)*A=(if i then V else U)*A:=by cases i; exact hQ; exact hP
  have hstep (i j k:Bool):
      A*(if i then P else Q)*A*(if j then P else Q)*A*(if k then P else Q)*A=
       (if i then V else U)*(if j then V else U)*(if k then V else U)*A := by
    calc
      _=(A*(if i then P else Q)*A)*(if j then P else Q)*A*(if k then P else Q)*A:=by rfl
      _=((if i then V else U)*A)*(if j then P else Q)*A*(if k then P else Q)*A:=by rw [hSel i]
      _=(if i then V else U)*(A*(if j then P else Q)*A)*(if k then P else Q)*A:=by noncomm_ring
      _=(if i then V else U)*((if j then V else U)*A)*(if k then P else Q)*A:=by rw [hSel j]
      _=(if i then V else U)*(if j then V else U)*(A*(if k then P else Q)*A):=by noncomm_ring
      _=(if i then V else U)*(if j then V else U)*((if k then V else U)*A):=by rw [hSel k]
      _=_:=by noncomm_ring
  have hsum:V*U*V*A+U*V*U*A=0:=by
    have hh:A*(P+Q)*A*(P+Q)*A*(P+Q)*A=0:=by
      rw [hPQ]; simpa using hA4
    calc
      _=(V+U)*(V+U)*(V+U)*A:=by
        calc
          _=V*U*V*A+U*V*U*A+V*(V*V)*A+V*V*U*A+V*(U*U)*A+
              U*(V*V)*A+U*U*V*A+U*(U*U)*A:=by rw [hUU,hVV]; simp
          _=_:=by noncomm_ring
      _=A*(P+Q)*A*(P+Q)*A*(P+Q)*A:=by
        have he:A*(P+Q)*A=(V+U)*A:=by rw [mul_add,add_mul,hP,hQ,add_mul]
        symm
        calc
          _=(A*(P+Q)*A)*(P+Q)*A*(P+Q)*A:=rfl
          _=((V+U)*A)*(P+Q)*A*(P+Q)*A:=by rw [he]
          _=(V+U)*(A*(P+Q)*A)*(P+Q)*A:=by noncomm_ring
          _=(V+U)*((V+U)*A)*(P+Q)*A:=by rw [he]
          _=(V+U)*(V+U)*(A*(P+Q)*A):=by noncomm_ring
          _=_:=by rw [he]; noncomm_ring
      _=0:=hh
  have hU:U*V*U*A=0:=by
    have hh:=congrArg (fun x:R=>P*x) hsum
    have he:P*(V*U*V*A+U*V*U*A)=U*V*U*A:=by
      calc
        _=(P*V)*U*V*A+(P*U)*V*U*A:=by noncomm_ring
        _=_:=by rw [hPV,hPU]; simp
    rw [he,mul_zero] at hh
    exact hh
  have hV:V*U*V*A=0:=by simpa [hU] using hsum
  intro i j k
  rw [hstep]
  cases i <;> cases j <;> cases k
  · change U*U*U*A=0; rw [hUU,zero_mul,zero_mul]
  · change U*U*V*A=0; rw [hUU,zero_mul,zero_mul]
  · exact hU
  · change U*V*V*A=0; calc
      _=U*(V*V)*A:=by noncomm_ring
      _=0:=by rw [hVV,mul_zero,zero_mul]
  · change V*U*U*A=0; calc
      _=V*(U*U)*A:=by noncomm_ring
      _=0:=by rw [hUU,mul_zero,zero_mul]
  · exact hV
  · change V*V*U*A=0; rw [hVV,zero_mul,zero_mul]
  · change V*V*V*A=0; rw [hVV,zero_mul,zero_mul]

#print axioms alternating_gate
end RankFiveQ1DistinctPaths
