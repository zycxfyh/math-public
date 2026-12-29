import RankFiveQ1RestrictedAlternating

noncomputable section
namespace RankFiveQ1ThreeContinuation
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Three A's after an arbitrary vector in the restricted space.
The only surviving alternating two-gate paths have opposite outputs.
If A³x=0 they vanish separately, so arbitrary middle projectors
cannot break cancellation. -/
theorem three_gate (A P Q U V:E)(hPQ:P+Q=1)
    (hP:A*P*A=V*A)(hQ:A*Q*A=U*A)
    (hVV:V*V=0)(hUU:U*U=0)(hPV:P*V=0)(hPU:P*U=U)
    (x:W)(hz:A (A (A x))=0):
    ∀i j:Bool,(A*(if i then P else Q)*A*(if j then P else Q)*A) x=0 := by
  have hsum:A*A*A=V*U*A+U*V*A:=by
    have he:A*(P+Q)*A=(V+U)*A:=by rw [mul_add,add_mul,hP,hQ,add_mul]
    calc
      _=A*(P+Q)*A*(P+Q)*A:=by simp [hPQ]
      _=(V+U)*((V+U)*A):=by
        calc
          _=(A*(P+Q)*A)*(P+Q)*A:=rfl
          _=((V+U)*A)*(P+Q)*A:=by rw [he]
          _=(V+U)*(A*(P+Q)*A):=by noncomm_ring
          _=_:=by rw [he]
      _=V*U*A+U*V*A+(V*V)*A+(U*U)*A:=by noncomm_ring
      _=_:=by rw [hVV,hUU]; simp
  have hproj:P*(V*U*A+U*V*A)=U*V*A:=by
    calc
      _=(P*V)*U*A+(P*U)*V*A:=by noncomm_ring
      _=_:=by rw [hPV,hPU]; simp
  have hh:=congrArg (fun f:E=>f x) hsum
  change A (A (A x))=(V*U*A+U*V*A) x at hh
  have hU':(U*V*A) x=0:=by
    calc
      _=(P*(V*U*A+U*V*A)) x:=by rw [hproj]
      _=P (A (A (A x))):=by rw [←hsum]; rfl
      _=0:=by rw [hz,map_zero]
  have hV':(V*U*A) x=0:=by
    rw [hz,LinearMap.add_apply,hU',add_zero] at hh
    exact hh.symm
  have hSel (i:Bool):A*(if i then P else Q)*A=(if i then V else U)*A:=by cases i; exact hQ; exact hP
  have hstep (i j:Bool):
      A*(if i then P else Q)*A*(if j then P else Q)*A=
       (if i then V else U)*(if j then V else U)*A := by
    calc
      _=((if i then V else U)*A)*(if j then P else Q)*A:=by rw [hSel i]
      _=(if i then V else U)*(A*(if j then P else Q)*A):=by noncomm_ring
      _=_:=by rw [hSel j]; noncomm_ring
  intro i j
  rw [hstep]
  cases i <;> cases j
  · change (U*U*A) x=0; rw [hUU,zero_mul,LinearMap.zero_apply]
  · exact hU'
  · exact hV'
  · change (V*V*A) x=0; rw [hVV,zero_mul,LinearMap.zero_apply]

#print axioms three_gate
end RankFiveQ1ThreeContinuation
