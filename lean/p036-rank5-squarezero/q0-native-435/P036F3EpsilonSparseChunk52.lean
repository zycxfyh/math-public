import P036F3EpsilonSparseChunk
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert52:Cert:={goal:=[(([false,true,false,true,true],false),1)],coeffs:=[(72,1),(10,1),(8,2),(82,2),(74,2),(20,1),(54,2),(86,2),(42,2),(40,2),(50,1)],tail:=[(([false,false,false,false,true,false],false),2),(([false,true,false,false,true,true],false),2),(([false,true,false,true,false,true],false),2),(([false,true,true,false,false,true],false),2),(([false,true,true,true,true,true],false),2),(([false,true,false,true,true,false],false),2),(([false,true,true,false,true,false],false),2),(([false,true,true,true,false,false],false),2),(([false,false,false,false,false,true],false),1)]}
def c52_part0:List (Nat×F):=[(72,1),(10,1),(8,2),(82,2)]
def c52_part1:List (Nat×F):=[(74,2),(20,1),(54,2),(86,2)]
def c52_part2:List (Nat×F):=[(42,2),(40,2),(50,1)]
theorem c52_coeffs:cert52.coeffs=c52_part0++c52_part1++c52_part2:=by rfl
def c52_acc0:Expr:=[(([false,false,false,false,false,true],false),2),(([false,true,true,true,false,false],false),1),(([false,true,true,false,true,false],false),1),(([false,true,false,true,true,false],false),1),(([false,true,true,true,true,true],false),1),(([false,true,true,false,false,true],false),1),(([false,true,false,true,false,true],false),1),(([false,true,false,false,true,true],false),1),(([false,false,false,false,true,false],false),1)]
theorem c52_step0:norm (neg cert52.tail)=c52_acc0:=by decide
def c52_acc1:Expr:=[(([false,false,false,false,true,false],false),1),(([false,false,true,true,false],false),1),(([false,false,true,false,true],false),2),(([false,false,false,true,false],false),1),(([false,false,false,false,true],false),2),(([false,true,true,true,true,false],false),2),(([false,true,true,false,false,false],false),2),(([false,true,true,false,false],false),1),(([false,true,true,true,false],false),2),(([false,true,false,true,false,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,false,false,false,false],false),2),(([false,true,false,false,false],false),1),(([false,true,false,true,false],false),2),(([false,true,true,true,false,true],false),2),(([false,true,true,false,true,true],false),2),(([false,true,true,false,true],false),1),(([false,true,true,true,true],false),2),(([false,true,false,true,true,true],false),2),(([false,true,false,false,false,true],false),2),(([false,true,false,false,true],false),1),(([false,true,false,true,true],false),2),(([false,false,false,false,false,true],false),2)]
theorem c52_step1:push (neg (comb rows c52_part2)) c52_acc0=c52_acc1:=by decide
def c52_acc2:Expr:=[(([false,false,false,false,true,false],false),1),(([false,false,true,true,false],false),1),(([false,false,true,false,true],false),1),(([false,false,false,true,false],false),1),(([false,true,false,true,false],false),2),(([false,false,false,false,false,true],false),1),(([false,true,true,true,false,false],false),1),(([false,true,true,false,true,false],false),1),(([false,true,false,true,true,false],false),1),(([false,true,true,true,true,false],false),2),(([false,true,true,true,false],false),1),(([false,true,true,false,false,false],false),2),(([false,true,true,false,false],false),1),(([false,true,false,true,false,false],false),2),(([false,true,false,false,true,false],false),2),(([false,true,false,false,false,false],false),1),(([false,true,false,false,false],false),2),(([false,true,false,true,true],false),2),(([false,false,true,true,true,true],false),1),(([false,false,true,true,false,true],false),2),(([false,false,true,false,true,true],false),2),(([false,false,true,false,false,true],false),1),(([false,false,true,true,true],false),2),(([false,false,false,true,true,true],false),2),(([false,false,false,true,false,true],false),1),(([false,false,false,false,true,true],false),1),(([false,false,false,true,true],false),1)]
theorem c52_step2:push (neg (comb rows c52_part1)) c52_acc1=c52_acc2:=by decide
def c52_acc3:Expr:=[(([false,true,false,true,true],false),2)]
theorem c52_step3:push (neg (comb rows c52_part0)) c52_acc2=c52_acc3:=by decide
theorem cert52_good:good rows cert52=true:=by
  apply good_of_push rows cert52
  rw [c52_coeffs]
  simp only [comb_append,neg_append,push_append]
  rw [c52_step0,c52_step1,c52_step2,c52_step3]
  decide
theorem cert52_tail:tailLong cert52.tail=true:=by decide
theorem cut52 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,true,true] v)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert52 cert52_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert52.tail cert52_tail hv hw] at hh
  simpa [cert52,eval,val] using hh
end P036F3EpsilonCert
