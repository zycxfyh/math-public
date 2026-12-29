import P036F3EpsilonSparseChunk
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert49:Cert:={goal:=[(([false,false,false,true,true],true),1)],coeffs:=[(13,1)],tail:=[(([false,false,false,false,true,true],true),1)]}
def c49_part0:List (Nat×F):=[(13,1)]
theorem c49_coeffs:cert49.coeffs=c49_part0:=by rfl
def c49_acc0:Expr:=[(([false,false,false,false,true,true],true),2)]
theorem c49_step0:norm (neg cert49.tail)=c49_acc0:=by decide
def c49_acc1:Expr:=[(([false,false,false,true,true],true),2)]
theorem c49_step1:push (neg (comb rows c49_part0)) c49_acc0=c49_acc1:=by decide
theorem cert49_good:good rows cert49=true:=by
  apply good_of_push rows cert49
  rw [c49_coeffs]
  try simp only [comb_append,neg_append,push_append]
  rw [c49_step0,c49_step1]
  decide
theorem cert49_tail:tailLong cert49.tail=true:=by decide
theorem cut49 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,true,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert49 cert49_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert49.tail cert49_tail hv hw] at hh
  simpa [cert49,eval,val] using hh
end P036F3EpsilonCert
