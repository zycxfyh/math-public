import P036F3SplitUpper12CertBase
set_option maxRecDepth 4096
/- UNCOMPILED certificate fragments, exact original rows. -/
namespace P036F3SplitUpper12Cert
open P036F3PointwiseCert P036F3EpsilonCert RankFiveQ1DoubleWord
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def state1:Expr:=[(([true,true,true,false,false,false,true],false),1),(([true,true,true,false,false,true,false],false),2),(([true,true,true,false,false,true,true],false),2),(([true,true,true,false,true,false,false],false),1),(([true,true,true,false,true,false,true],false),2),(([true,true,true,false,true,true,false],false),1),(([true,true,true,false,true,true,true],false),2),(([true,true,true,false,true],false),1),(([true,true,true,true,false,false,false],false),1),(([true,true,true,true,false,true,true],false),2),(([true,true,true,true,true,false,false],false),2),(([true,true,true,true,true,false,true],false),2),(([true,true,true,true,true,true,false],false),1),(([true,true,true,true,true,true,true],false),1)]
def ds1:List OpDesc:=[(1,[true,true,true],[]),(5,[true,true,true],[]),(0,[],[false]),(0,[],[true]),(0,[],[false,false,false]),(0,[],[false,true,true])]
def cert1:Cert:={goal:=state0,coeffs:=[(0,1),(1,2),(2,2),(3,2),(4,1),(5,2)],tail:=state1}
theorem cert1_good:good (rowsFor ds1) cert1=true:=by decide
theorem cut1 (A T:Ew)(x:W)(h:∀i y,evalOp A T y (opTerms i)=0):
    eval A T x x state0=eval A T x x state1:=
  cert_sound A T x x (rowsFor ds1) (rowsFor_sound A T x h ds1) cert1 cert1_good
def state2:Expr:=[(([true,true,true,false,false,false,true],false),1),(([true,true,true,false,false,true,false],false),2),(([true,true,true,false,false,true,true],false),2),(([true,true,true,false,true,false,false],false),1),(([true,true,true,false,true,false,true],false),2),(([true,true,true,false,true,true,false],false),1),(([true,true,true,false,true,true,true],false),2),(([true,true,true,false,true],false),1),(([true,true,true,true,false,false,false],false),1),(([true,true,true,true,false,true,true],false),2),(([true,true,true,true,true,false,false],false),2),(([true,true,true,true,true,false,true],false),2),(([true,true,true,true,true,true,false],false),1),(([true,true,true,true,true,true,true],false),1),(([true,true,true,true],false),1),(([false,true,true,true,true],false),2),(([false,true,true,true,true,true],false),2),(([true,false,true,true,true,true],false),2),(([true,true,true,true,false,false],false),2),(([true,true,true,true,false,true],false),2)]
def ds2:List OpDesc:=[(0,[],[]),(0,[false],[]),(0,[false],[true]),(0,[true,false],[]),(0,[],[false,false]),(0,[],[false,true])]
def cert2:Cert:={goal:=state1,coeffs:=[(0,2),(1,1),(2,1),(3,1),(4,1),(5,1)],tail:=state2}
theorem cert2_good:good (rowsFor ds2) cert2=true:=by decide
theorem cut2 (A T:Ew)(x:W)(h:∀i y,evalOp A T y (opTerms i)=0):
    eval A T x x state1=eval A T x x state2:=
  cert_sound A T x x (rowsFor ds2) (rowsFor_sound A T x h ds2) cert2 cert2_good
def state3:Expr:=[(([true,true,true,false,false,false,true],false),1),(([true,true,true,false,false,true,false],false),2),(([true,true,true,false,false,true,true],false),1),(([true,true,true,false,true,false,false],false),1),(([true,true,true,false,true,true,false],false),1),(([true,true,true,false,true,true,true],false),2),(([true,true,true,false,true],false),1),(([true,true,true,true,false,false,false],false),1),(([true,true,true,true,false,true,true],false),2),(([true,true,true,true,true,false,false],false),2),(([true,true,true,true,true,false,true],false),2),(([true,true,true,true,true,true,false],false),1),(([true,true,true,true,true,true,true],false),1),(([true,true,true,true],false),1),(([false,true,true,true,true],false),2),(([false,true,true,true,true,true],false),2),(([true,false,true,true,true,true],false),2),(([true,true,true,true,false,false],false),2),(([true,true,true,true,false,true],false),2),(([true,true,true,true,true,false],false),1),(([false,false,true,true,true,true,true],false),1),(([false,true,true,true,true,false,true],false),2),(([true,true,false,true,false,true,true],false),2),(([true,true,false,true,true,false,true],false),1),(([true,false,true,true,true,true,true],false),2),(([false,true,true,true,true,true,true],false),2)]
def ds3:List OpDesc:=[(0,[],[true,false]),(0,[false,false],[true]),(0,[false],[false,true]),(5,[true,true],[true]),(0,[true,false],[true]),(0,[false],[true,true])]
def cert3:Cert:={goal:=state2,coeffs:=[(0,2),(1,2),(2,1),(3,1),(4,1),(5,1)],tail:=state3}
theorem cert3_good:good (rowsFor ds3) cert3=true:=by decide
theorem cut3 (A T:Ew)(x:W)(h:∀i y,evalOp A T y (opTerms i)=0):
    eval A T x x state2=eval A T x x state3:=
  cert_sound A T x x (rowsFor ds3) (rowsFor_sound A T x h ds3) cert3 cert3_good
end P036F3SplitUpper12Cert
