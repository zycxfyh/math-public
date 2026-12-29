import P036F3PointwiseSequence
/- UNCOMPILED one new reusable bridge. Generalize the existing verified
   actual_sequence_relation from zero annihilation to the exact value at
   each even start. Keep the same native list evaluator and shift map. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
variable {W V:Type*}[AddCommGroup W][Module F W][AddCommGroup V][Module F V]

theorem actual_sequence_value (l:P)(B:Module.End F W)(s:Nat→V)
    (g:Nat→W)(J:W→ₗ[F]V)
    (hstep:∀n,g (n+1)=B (g n))
    (hdiff:∀n,s (2*n+2)-s (2*n)=J (g n))(n:Nat):
    ev (shift V) (recurrenceCoeffs l) s (2*n)=J (ev B l (g n)):=by
  have he:ev (shift V) (recurrenceCoeffs l)=
      ev ((shift V)*(shift V)) l*((shift V)*(shift V)-1):=by
    rw [recurrenceCoeffs,ev_normalize,ev_mul,ev_even,evalAP]
  rw [he,Module.End.mul_apply]
  let f:=((shift V)*(shift V)-1) s
  have hfn:(fun i=>f (2*i))=(fun i=>J (g i)):=by
    funext i
    change s (2*i+1+1)-s (2*i)=J (g i)
    rw [show 2*i+1+1=2*i+2 by omega,hdiff]
  change ev ((shift V)*(shift V)) l f (2*n)=J (ev B l (g n))
  rw [shift2_projection,hfn,shift_eval_map,shift_eval_orbit B g hstep]
end P036F3PointwiseSound
