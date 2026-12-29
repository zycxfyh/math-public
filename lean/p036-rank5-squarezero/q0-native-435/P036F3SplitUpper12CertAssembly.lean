import P036F3SplitUpper12CertData11
/- UNCOMPILED exact certificate assembly. Each equality uses the already
 checked previous native sparse cert_sound; no second sign certificate. -/
namespace P036F3SplitUpper12Cert
open P036F3PointwiseCert P036F3EpsilonCert RankFiveQ1DoubleWord
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W
theorem target_eval_zero (A T:Ew)(x:W)(h:∀i y,evalOp A T y (opTerms i)=0):
    eval A T x x state0=0:=by
  calc
    _=eval A T x x state1:=cut1 A T x h
    _=eval A T x x state2:=cut2 A T x h
    _=eval A T x x state3:=cut3 A T x h
    _=eval A T x x state4:=cut4 A T x h
    _=eval A T x x state5:=cut5 A T x h
    _=eval A T x x state6:=cut6 A T x h
    _=eval A T x x state7:=cut7 A T x h
    _=eval A T x x state8:=cut8 A T x h
    _=eval A T x x state9:=cut9 A T x h
    _=eval A T x x state10:=cut10 A T x h
    _=eval A T x x state11:=cut11 A T x h
    _=eval A T x x state12:=cut12 A T x h
    _=eval A T x x state13:=cut13 A T x h
    _=eval A T x x state14:=cut14 A T x h
    _=eval A T x x state15:=cut15 A T x h
    _=eval A T x x state16:=cut16 A T x h
    _=eval A T x x state17:=cut17 A T x h
    _=eval A T x x state18:=cut18 A T x h
    _=eval A T x x state19:=cut19 A T x h
    _=eval A T x x state20:=cut20 A T x h
    _=eval A T x x state21:=cut21 A T x h
    _=eval A T x x state22:=cut22 A T x h
    _=eval A T x x state23:=cut23 A T x h
    _=eval A T x x state24:=cut24 A T x h
    _=eval A T x x state25:=cut25 A T x h
    _=eval A T x x state26:=cut26 A T x h
    _=eval A T x x state27:=cut27 A T x h
    _=eval A T x x state28:=cut28 A T x h
    _=eval A T x x state29:=cut29 A T x h
    _=eval A T x x state30:=cut30 A T x h
    _=eval A T x x state31:=cut31 A T x h
    _=0:=rfl
end P036F3SplitUpper12Cert
