import LovaszFourNineUnionRowP0K68
import LovaszFourNineUnionFastProbe
namespace LovaszMin.FourNineUnionCertificate
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem n9BlockP0K68ReuseHeavy : fastBlock 33 68 [71] n9RowP0K68=true := by
  exact heavyFastProbe
#print axioms n9BlockP0K68ReuseHeavy
end LovaszMin.FourNineUnionCertificate
