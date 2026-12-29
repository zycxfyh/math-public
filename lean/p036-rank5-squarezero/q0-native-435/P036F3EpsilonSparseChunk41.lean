import P036F3EpsilonSparseChunk
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert41:Cert:={goal:=[(([false,false,true,false,true],true),1)],coeffs:=[(13,2),(51,1),(7,2),(83,1),(105,2),(33,2),(23,1),(67,1),(31,2),(65,2),(41,2),(47,2),(73,2),(79,1)],tail:=[(([false,false,false,true,false,true],true),2),(([false,false,true,false,false,true],true),2),(([false,false,true,true,true,true],true),2),(([false,false,false,false,true,true],true),1),(([false,false,false,true,true,false],true),1),(([false,false,true,false,true,false],true),1),(([false,false,true,true,false,false],true),1),(([false,true,false,false,true,false],true),2),(([false,true,false,true,false,false],true),2),(([false,true,true,false,false,false],true),2),(([false,true,true,true,true,false],true),2),(([true,false,false,false,true,false],true),2),(([true,false,false,true,false,false],true),2),(([true,false,true,false,false,false],true),2),(([true,false,true,true,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,true,true,false,true,false],true),2),(([true,true,true,true,false,false],true),2)]}
def c41_part0:List (Nat×F):=[(13,2),(51,1),(7,2),(83,1)]
def c41_part1:List (Nat×F):=[(105,2),(33,2),(23,1),(67,1)]
def c41_part2:List (Nat×F):=[(31,2),(65,2),(41,2),(47,2)]
def c41_part3:List (Nat×F):=[(73,2),(79,1)]
theorem c41_coeffs:cert41.coeffs=c41_part0++c41_part1++c41_part2++c41_part3:=by rfl
def c41_acc0:Expr:=[(([true,true,true,true,false,false],true),1),(([true,true,true,false,true,false],true),1),(([true,true,false,true,true,false],true),1),(([true,false,true,true,true,false],true),1),(([true,false,true,false,false,false],true),1),(([true,false,false,true,false,false],true),1),(([true,false,false,false,true,false],true),1),(([false,true,true,true,true,false],true),1),(([false,true,true,false,false,false],true),1),(([false,true,false,true,false,false],true),1),(([false,true,false,false,true,false],true),1),(([false,false,true,true,false,false],true),2),(([false,false,true,false,true,false],true),2),(([false,false,false,true,true,false],true),2),(([false,false,false,false,true,true],true),2),(([false,false,true,true,true,true],true),1),(([false,false,true,false,false,true],true),1),(([false,false,false,true,false,true],true),1)]
theorem c41_step0:norm (neg cert41.tail)=c41_acc0:=by decide
def c41_acc1:Expr:=[(([false,false,true,true,false,false],true),1),(([false,false,true,false,true,false],true),1),(([false,false,false,true,true,false],true),1),(([false,false,false,false,true,true],true),2),(([false,false,true,true,true,true],true),1),(([false,false,true,false,false,true],true),1),(([false,false,false,true,false,true],true),1),(([true,true,true,true,true,false],true),1),(([true,true,true,false,false,false],true),1),(([true,true,true,false,false],true),2),(([true,true,true,true,false],true),2),(([true,true,false,true,false,false],true),1),(([true,true,false,false,true,false],true),1),(([true,true,false,false,false,false],true),2),(([true,true,false,false,false],true),1),(([true,true,false,true,false],true),1),(([true,false,true,true,false,false],true),1),(([true,false,true,false,true,false],true),1),(([true,false,true,false,false],true),1),(([true,false,true,true,false],true),1),(([true,false,false,true,true,false],true),1),(([true,false,false,false,false,false],true),1),(([true,false,false,false,false],true),2),(([true,false,false,true,false],true),2),(([false,true,true,true,false,false],true),1),(([false,true,true,false,true,false],true),1),(([false,true,true,false,false],true),1),(([false,true,true,true,false],true),1),(([false,true,false,true,true,false],true),1),(([false,true,false,false,false,false],true),1),(([false,true,false,false,false],true),2),(([false,true,false,true,false],true),2),(([false,false,true,true,true,false],true),1),(([false,false,true,false,false,false],true),1),(([false,false,true,false,false],true),2),(([false,false,true,true,false],true),2),(([false,false,false,true,false,false],true),1),(([false,false,false,false,true,false],true),1),(([false,false,false,false,false,false],true),2),(([false,false,false,false,false],true),1),(([false,false,false,true,false],true),1)]
theorem c41_step1:push (neg (comb rows c41_part3)) c41_acc0=c41_acc1:=by decide
def c41_acc2:Expr:=[(([false,false,false,false,true,true],true),2),(([false,false,true,true,true,true],true),1),(([false,false,true,false,false,true],true),1),(([false,false,false,true,false,true],true),1),(([true,true,true,true,false],true),1),(([true,false,false,true,false],true),1),(([false,true,false,true,false],true),1),(([false,false,true,true,false],true),1),(([true,true,true,false,true,false],true),2),(([true,true,false,true,true,false],true),2),(([true,false,true,true,true,false],true),2),(([true,false,false,false,true,false],true),2),(([false,true,true,true,true,false],true),2),(([false,true,false,false,true,false],true),2),(([false,false,true,true,false,false],true),1),(([true,true,false,false,false,false],true),2),(([true,true,false,false,false],true),1),(([false,false,false,false,false,false],true),2),(([false,false,false,false,false],true),1)]
theorem c41_step2:push (neg (comb rows c41_part2)) c41_acc1=c41_acc2:=by decide
def c41_acc3:Expr:=[(([false,false,false,false,true,true],true),2),(([false,false,true,true,true,true],true),1),(([false,false,true,false,false,true],true),1),(([false,false,false,true,false,true],true),1),(([false,false,true,true,false,false],true),1),(([false,false,false,false,false,false],true),2),(([false,false,false,false,false],true),1),(([false,false,true,false,true,false],true),1),(([false,false,false,true,true,false],true),1),(([false,false,true,true,false],true),2)]
theorem c41_step3:push (neg (comb rows c41_part1)) c41_acc2=c41_acc3:=by decide
def c41_acc4:Expr:=[(([false,false,true,false,true],true),2)]
theorem c41_step4:push (neg (comb rows c41_part0)) c41_acc3=c41_acc4:=by decide
theorem cert41_good:good rows cert41=true:=by
  apply good_of_push rows cert41
  rw [c41_coeffs]
  simp only [comb_append,neg_append,push_append]
  rw [c41_step0,c41_step1,c41_step2,c41_step3,c41_step4]
  decide
theorem cert41_tail:tailLong cert41.tail=true:=by decide
theorem cut41 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,false,true,false,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert41 cert41_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert41.tail cert41_tail hv hw] at hh
  simpa [cert41,eval,val] using hh
end P036F3EpsilonCert
