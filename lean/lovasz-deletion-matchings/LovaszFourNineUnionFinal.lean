import LovaszFourNineUnionProfileCert0
import LovaszFourNineUnionProfileCert1
import LovaszFourNineUnionProfileCert2
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineUnionOrbits FourNinePairProfiles FourNineReduction FourNineUnionReduction
open Classical
noncomputable section
theorem complete_union_certificate : ∀ p : Fin 3,∀ b∈representatives p,RejectsSecond (profileIndex p) b :=
  fin3Cases _ profileCert0 profileCert1 profileCert2

theorem original_bad9_excluded (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High9 g).card≤4 :=
  original_bad9_excluded_if_union_certified complete_union_certificate g ds ha hm
#print axioms complete_union_certificate
#print axioms original_bad9_excluded
end
end LovaszMin.FourNineUnionCertificate
