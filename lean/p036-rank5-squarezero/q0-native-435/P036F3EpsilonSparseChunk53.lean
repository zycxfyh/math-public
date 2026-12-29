import P036F3EpsilonSparseChunk
set_option maxRecDepth 4096
namespace P036F3EpsilonCert
open P036F3PointwiseCert RankFiveQ1DoubleWord P036F3Epsilon
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def cert53:Cert:={goal:=[(([false,true,false,true,true],true),1)],coeffs:=[(73,1),(11,1),(9,2),(83,2),(75,2),(21,1),(55,2),(87,2),(43,2),(41,2),(51,1)],tail:=[(([false,false,false,false,true,false],true),2),(([false,true,false,false,true,true],true),2),(([false,true,false,true,false,true],true),2),(([false,true,true,false,false,true],true),2),(([false,true,true,true,true,true],true),2),(([false,true,false,true,true,false],true),2),(([false,true,true,false,true,false],true),2),(([false,true,true,true,false,false],true),2),(([false,false,false,false,false,true],true),1)]}
def c53_part0:List (Nat×F):=[(73,1),(11,1),(9,2),(83,2)]
def c53_part1:List (Nat×F):=[(75,2),(21,1),(55,2),(87,2)]
def c53_part2:List (Nat×F):=[(43,2),(41,2),(51,1)]
theorem c53_coeffs:cert53.coeffs=c53_part0++c53_part1++c53_part2:=by rfl
def c53_acc0:Expr:=[(([false,false,false,false,false,true],true),2),(([false,true,true,true,false,false],true),1),(([false,true,true,false,true,false],true),1),(([false,true,false,true,true,false],true),1),(([false,true,true,true,true,true],true),1),(([false,true,true,false,false,true],true),1),(([false,true,false,true,false,true],true),1),(([false,true,false,false,true,true],true),1),(([false,false,false,false,true,false],true),1)]
theorem c53_step0:norm (neg cert53.tail)=c53_acc0:=by decide
def c53_acc1:Expr:=[(([false,false,false,false,true,false],true),1),(([false,false,true,true,false],true),1),(([false,false,true,false,true],true),2),(([false,false,false,true,false],true),1),(([false,false,false,false,true],true),2),(([false,true,true,true,true,false],true),2),(([false,true,true,false,false,false],true),2),(([false,true,true,false,false],true),1),(([false,true,true,true,false],true),2),(([false,true,false,true,false,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,false,false,false,false],true),2),(([false,true,false,false,false],true),1),(([false,true,false,true,false],true),2),(([false,true,true,true,false,true],true),2),(([false,true,true,false,true,true],true),2),(([false,true,true,false,true],true),1),(([false,true,true,true,true],true),2),(([false,true,false,true,true,true],true),2),(([false,true,false,false,false,true],true),2),(([false,true,false,false,true],true),1),(([false,true,false,true,true],true),2),(([false,false,false,false,false,true],true),2)]
theorem c53_step1:push (neg (comb rows c53_part2)) c53_acc0=c53_acc1:=by decide
def c53_acc2:Expr:=[(([false,false,false,false,true,false],true),1),(([false,false,true,true,false],true),1),(([false,false,true,false,true],true),1),(([false,false,false,true,false],true),1),(([false,true,false,true,false],true),2),(([false,false,false,false,false,true],true),1),(([false,true,true,true,false,false],true),1),(([false,true,true,false,true,false],true),1),(([false,true,false,true,true,false],true),1),(([false,true,true,true,true,false],true),2),(([false,true,true,true,false],true),1),(([false,true,true,false,false,false],true),2),(([false,true,true,false,false],true),1),(([false,true,false,true,false,false],true),2),(([false,true,false,false,true,false],true),2),(([false,true,false,false,false,false],true),1),(([false,true,false,false,false],true),2),(([false,true,false,true,true],true),2),(([false,false,true,true,true,true],true),1),(([false,false,true,true,false,true],true),2),(([false,false,true,false,true,true],true),2),(([false,false,true,false,false,true],true),1),(([false,false,true,true,true],true),2),(([false,false,false,true,true,true],true),2),(([false,false,false,true,false,true],true),1),(([false,false,false,false,true,true],true),1),(([false,false,false,true,true],true),1)]
theorem c53_step2:push (neg (comb rows c53_part1)) c53_acc1=c53_acc2:=by decide
def c53_acc3:Expr:=[(([false,true,false,true,true],true),2)]
theorem c53_step3:push (neg (comb rows c53_part0)) c53_acc2=c53_acc3:=by decide
theorem cert53_good:good rows cert53=true:=by
  apply good_of_push rows cert53
  rw [c53_coeffs]
  simp only [comb_append,neg_append,push_append]
  rw [c53_step0,c53_step1,c53_step2,c53_step3]
  decide
theorem cert53_tail:tailLong cert53.tail=true:=by decide
theorem cut53 {A J:Ew}{v w:W}(h:WordRel J A v w) (P:Ew)
  (hv:∀l:List Bool,6≤l.length→P (word A J l v)=0)
  (hw:∀l:List Bool,6≤l.length→P (word A J l w)=0):P (word A J [false,true,false,true,true] w)=0:=by
  have he:=cert_sound A J v w rows (rows_sound h) cert53 cert53_good
  have hh:=congrArg P he
  rw [tail_zero A J v w P cert53.tail cert53_tail hv hw] at hh
  simpa [cert53,eval,val] using hh
end P036F3EpsilonCert
