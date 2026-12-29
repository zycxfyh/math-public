import P036F3EpsilonSparseChunk
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert48:Cert:={goal:=[(([false,false,false,true,true],false),1)],coeffs:=[(12,1)],tail:=[(([false,false,false,false,true,true],false),1)]}
def c48_part0:List (Nat×F):=[(12,1)]
theorem c48_coeffs:cert48.coeffs=c48_part0:=by rfl
def c48_acc0:Expr:=[(([false,false,false,false,true,true],false),2)]
theorem c48_step0:norm (neg cert48.tail)=c48_acc0:=by decide
def c48_acc1:Expr:=[(([false,false,false,true,true],false),2)]
theorem c48_step1:push (neg (comb rows c48_part0)) c48_acc0=c48_acc1:=by decide
theorem cert48_good:good rows cert48=true:=by
  apply good_of_push rows cert48
  rw [c48_coeffs]
  try simp only [comb_append,neg_append,push_append]
  rw [c48_step0,c48_step1]
  decide
theorem cert48_tail:tailLong cert48.tail=true:=by decide
theorem cut48 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,false,true,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert48 cert48_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert48.tail cert48_tail hv hw] at hh
  simpa [cert48,eval,val] using hh
end P036F3EpsilonCert
