import LovaszFourNineUnionRowProofP2K0
import LovaszFourNineUnionRowProofP2K2
import LovaszFourNineUnionRowProofP2K13
import LovaszFourNineUnionRowProofP2K14
import LovaszFourNineUnionRowProofP2K15
import LovaszFourNineUnionRowProofP2K17
import LovaszFourNineUnionRowProofP2K28
import LovaszFourNineUnionRowProofP2K29
import LovaszFourNineUnionRowProofP2K30
import LovaszFourNineUnionRowProofP2K32
import LovaszFourNineUnionRowProofP2K43
import LovaszFourNineUnionRowProofP2K44
import LovaszFourNineUnionRowProofP2K74
import LovaszFourNineUnionRowProofP2K91
import LovaszFourNineUnionRowProofP2K92
import LovaszFourNineUnionRowProofP2K94
import LovaszFourNineUnionRowProofP2K95
import LovaszFourNineUnionRowProofP2K99
import LovaszFourNineUnionRowProofP2K101
import LovaszFourNineUnionRowProofP2K102
import LovaszFourNineUnionRowProofP2K104
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineUnionOrbits FourNinePairProfiles
theorem profileCert2 : ∀ b∈representatives 2,RejectsSecond (profileIndex 2) b := by
  intro b hb
  change b∈[0,2,13,14,15,17,28,29,30,32,43,44,74,91,92,94,95,99,101,102,104] at hb
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowProofP2K0
  · exact rowProofP2K2
  · exact rowProofP2K13
  · exact rowProofP2K14
  · exact rowProofP2K15
  · exact rowProofP2K17
  · exact rowProofP2K28
  · exact rowProofP2K29
  · exact rowProofP2K30
  · exact rowProofP2K32
  · exact rowProofP2K43
  · exact rowProofP2K44
  · exact rowProofP2K74
  · exact rowProofP2K91
  · exact rowProofP2K92
  · exact rowProofP2K94
  · exact rowProofP2K95
  · exact rowProofP2K99
  · exact rowProofP2K101
  · exact rowProofP2K102
  · exact rowProofP2K104
#print axioms profileCert2
end LovaszMin.FourNineUnionCertificate
