import LovaszFourNineUnionRowProofP1K0
import LovaszFourNineUnionRowProofP1K2
import LovaszFourNineUnionRowProofP1K13
import LovaszFourNineUnionRowProofP1K14
import LovaszFourNineUnionRowProofP1K15
import LovaszFourNineUnionRowProofP1K17
import LovaszFourNineUnionRowProofP1K28
import LovaszFourNineUnionRowProofP1K29
import LovaszFourNineUnionRowProofP1K30
import LovaszFourNineUnionRowProofP1K32
import LovaszFourNineUnionRowProofP1K43
import LovaszFourNineUnionRowProofP1K44
import LovaszFourNineUnionRowProofP1K74
import LovaszFourNineUnionRowProofP1K91
import LovaszFourNineUnionRowProofP1K92
import LovaszFourNineUnionRowProofP1K94
import LovaszFourNineUnionRowProofP1K95
import LovaszFourNineUnionRowProofP1K99
import LovaszFourNineUnionRowProofP1K101
import LovaszFourNineUnionRowProofP1K102
import LovaszFourNineUnionRowProofP1K104
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineUnionOrbits FourNinePairProfiles
theorem profileCert1 : ∀ b∈representatives 1,RejectsSecond (profileIndex 1) b := by
  intro b hb
  change b∈[0,2,13,14,15,17,28,29,30,32,43,44,74,91,92,94,95,99,101,102,104] at hb
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowProofP1K0
  · exact rowProofP1K2
  · exact rowProofP1K13
  · exact rowProofP1K14
  · exact rowProofP1K15
  · exact rowProofP1K17
  · exact rowProofP1K28
  · exact rowProofP1K29
  · exact rowProofP1K30
  · exact rowProofP1K32
  · exact rowProofP1K43
  · exact rowProofP1K44
  · exact rowProofP1K74
  · exact rowProofP1K91
  · exact rowProofP1K92
  · exact rowProofP1K94
  · exact rowProofP1K95
  · exact rowProofP1K99
  · exact rowProofP1K101
  · exact rowProofP1K102
  · exact rowProofP1K104
#print axioms profileCert1
end LovaszMin.FourNineUnionCertificate
