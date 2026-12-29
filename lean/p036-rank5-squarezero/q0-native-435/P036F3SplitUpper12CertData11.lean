import P036F3SplitUpper12CertData10
set_option maxRecDepth 4096
/- UNCOMPILED certificate fragments, exact original rows. -/
namespace P036F3SplitUpper12Cert
open P036F3PointwiseCert P036F3EpsilonCert RankFiveQ1DoubleWord
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
def state31:Expr:=[]
def ds31:List OpDesc:=[(5,[false,true,false],[true]),(9,[],[]),(7,[],[])]
def cert31:Cert:={goal:=state30,coeffs:=[(0,1),(1,2),(2,1)],tail:=state31}
theorem cert31_good:good (rowsFor ds31) cert31=true:=by decide
theorem cut31 (A T:Ew)(x:W)(h:∀i y,evalOp A T y (opTerms i)=0):
    eval A T x x state30=eval A T x x state31:=
  cert_sound A T x x (rowsFor ds31) (rowsFor_sound A T x h ds31) cert31 cert31_good
end P036F3SplitUpper12Cert
