import LovaszFourNineUnionRowProofP0K0
import LovaszFourNineUnionRowProofP0K2
import LovaszFourNineUnionRowProofP0K3
import LovaszFourNineUnionRowProofP0K5
import LovaszFourNineUnionRowProofP0K6
import LovaszFourNineUnionRowProofP0K8
import LovaszFourNineUnionRowProofP0K12
import LovaszFourNineUnionRowProofP0K13
import LovaszFourNineUnionRowProofP0K14
import LovaszFourNineUnionRowProofP0K15
import LovaszFourNineUnionRowProofP0K17
import LovaszFourNineUnionRowProofP0K18
import LovaszFourNineUnionRowProofP0K20
import LovaszFourNineUnionRowProofP0K21
import LovaszFourNineUnionRowProofP0K23
import LovaszFourNineUnionRowProofP0K27
import LovaszFourNineUnionRowProofP0K28
import LovaszFourNineUnionRowProofP0K29
import LovaszFourNineUnionRowProofP0K30
import LovaszFourNineUnionRowProofP0K32
import LovaszFourNineUnionRowProofP0K33
import LovaszFourNineUnionRowProofP0K35
import LovaszFourNineUnionRowProofP0K36
import LovaszFourNineUnionRowProofP0K38
import LovaszFourNineUnionRowProofP0K42
import LovaszFourNineUnionRowProofP0K43
import LovaszFourNineUnionRowProofP0K44
import LovaszFourNineUnionRowProofP0K45
import LovaszFourNineUnionRowProofP0K47
import LovaszFourNineUnionRowProofP0K48
import LovaszFourNineUnionRowProofP0K50
import LovaszFourNineUnionRowProofP0K51
import LovaszFourNineUnionRowProofP0K53
import LovaszFourNineUnionRowProofP0K57
import LovaszFourNineUnionRowProofP0K58
import LovaszFourNineUnionRowProofP0K59
import LovaszFourNineUnionRowProofP0K60
import LovaszFourNineUnionRowProofP0K62
import LovaszFourNineUnionRowProofP0K63
import LovaszFourNineUnionRowProofP0K65
import LovaszFourNineUnionRowProofP0K66
import LovaszFourNineUnionRowProofP0K68
import LovaszFourNineUnionRowProofP0K72
import LovaszFourNineUnionRowProofP0K73
import LovaszFourNineUnionRowProofP0K74
import LovaszFourNineUnionRowProofP0K90
import LovaszFourNineUnionRowProofP0K91
import LovaszFourNineUnionRowProofP0K92
import LovaszFourNineUnionRowProofP0K93
import LovaszFourNineUnionRowProofP0K94
import LovaszFourNineUnionRowProofP0K95
import LovaszFourNineUnionRowProofP0K96
import LovaszFourNineUnionRowProofP0K97
import LovaszFourNineUnionRowProofP0K98
import LovaszFourNineUnionRowProofP0K99
import LovaszFourNineUnionRowProofP0K100
import LovaszFourNineUnionRowProofP0K101
import LovaszFourNineUnionRowProofP0K102
import LovaszFourNineUnionRowProofP0K103
import LovaszFourNineUnionRowProofP0K104
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineUnionOrbits FourNinePairProfiles
theorem profileCert0 : ∀ b∈representatives 0,RejectsSecond (profileIndex 0) b := by
  intro b hb
  change b∈[0,2,3,5,6,8,12,13,14,15,17,18,20,21,23,27,28,29,30,32,33,35,36,38,42,43,44,45,47,48,50,51,53,57,58,59,60,62,63,65,66,68,72,73,74,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104] at hb
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rowProofP0K0
  · exact rowProofP0K2
  · exact rowProofP0K3
  · exact rowProofP0K5
  · exact rowProofP0K6
  · exact rowProofP0K8
  · exact rowProofP0K12
  · exact rowProofP0K13
  · exact rowProofP0K14
  · exact rowProofP0K15
  · exact rowProofP0K17
  · exact rowProofP0K18
  · exact rowProofP0K20
  · exact rowProofP0K21
  · exact rowProofP0K23
  · exact rowProofP0K27
  · exact rowProofP0K28
  · exact rowProofP0K29
  · exact rowProofP0K30
  · exact rowProofP0K32
  · exact rowProofP0K33
  · exact rowProofP0K35
  · exact rowProofP0K36
  · exact rowProofP0K38
  · exact rowProofP0K42
  · exact rowProofP0K43
  · exact rowProofP0K44
  · exact rowProofP0K45
  · exact rowProofP0K47
  · exact rowProofP0K48
  · exact rowProofP0K50
  · exact rowProofP0K51
  · exact rowProofP0K53
  · exact rowProofP0K57
  · exact rowProofP0K58
  · exact rowProofP0K59
  · exact rowProofP0K60
  · exact rowProofP0K62
  · exact rowProofP0K63
  · exact rowProofP0K65
  · exact rowProofP0K66
  · exact rowProofP0K68
  · exact rowProofP0K72
  · exact rowProofP0K73
  · exact rowProofP0K74
  · exact rowProofP0K90
  · exact rowProofP0K91
  · exact rowProofP0K92
  · exact rowProofP0K93
  · exact rowProofP0K94
  · exact rowProofP0K95
  · exact rowProofP0K96
  · exact rowProofP0K97
  · exact rowProofP0K98
  · exact rowProofP0K99
  · exact rowProofP0K100
  · exact rowProofP0K101
  · exact rowProofP0K102
  · exact rowProofP0K103
  · exact rowProofP0K104
#print axioms profileCert0
end LovaszMin.FourNineUnionCertificate
