import LovaszFourNineUnionBlockP1K0B0
import LovaszFourNineUnionBlockP1K0B1
import LovaszFourNineUnionBlockP1K0B2
import LovaszFourNineUnionBlockP1K0B3
import LovaszFourNineUnionBlockP1K0B4
import LovaszFourNineUnionBlockP1K0B5
import LovaszFourNineUnionBlockP1K0B6
import LovaszFourNineUnionBlockP1K0B7
import LovaszFourNineUnionBlockP1K0B8
import LovaszFourNineUnionBlockP1K0B9
import LovaszFourNineUnionBlockP1K0B10
import LovaszFourNineUnionBlockP1K0B11
import LovaszFourNineUnionBlockP1K0B12
import LovaszFourNineUnionBlockP1K0B13
import LovaszFourNineUnionBlockP1K0B14
import LovaszFourNineUnionBlockP1K0B15
import LovaszFourNineUnionBlockP1K0B16
import LovaszFourNineUnionBlockP1K0B17
import LovaszFourNineUnionBlockP1K0B18
import LovaszFourNineUnionBlockP1K0B19
import LovaszFourNineUnionBlockP1K0B20
import LovaszFourNineUnionBlockP1K0B21
import LovaszFourNineUnionBlockP1K0B22
import LovaszFourNineUnionBlockP1K0B23
import LovaszFourNineUnionBlockP1K0B24
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF
theorem rowProofP1K0 : RejectsSecond 0 0 := by
  let blocks : List (List Index) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19],[20,21,22],[23,24],[25,26,27],[28,29,30,31,32,33,34],[35,36,37],[38,39],[40,41,42],[43,44,45,46],[47,48,49],[50,51,52,53,54,55],[56,57,58],[59,60,61],[62,63,64],[65,66,67,68,69,70],[71,72,73],[74,75],[76,77,78],[79,80,81,82],[83,84,85],[86,87,88,89,90],[91,92,93],[94,95,96,97],[98,99,100],[101,102,103,104]]
  apply covered_second_sound (t:=n9RowP1K0) (blocks:=blocks)
  · intro c
    revert c
    decide +kernel
  · intro cs hc
    simp only [blocks,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9BlockP1K0B0
    · exact n9BlockP1K0B1
    · exact n9BlockP1K0B2
    · exact n9BlockP1K0B3
    · exact n9BlockP1K0B4
    · exact n9BlockP1K0B5
    · exact n9BlockP1K0B6
    · exact n9BlockP1K0B7
    · exact n9BlockP1K0B8
    · exact n9BlockP1K0B9
    · exact n9BlockP1K0B10
    · exact n9BlockP1K0B11
    · exact n9BlockP1K0B12
    · exact n9BlockP1K0B13
    · exact n9BlockP1K0B14
    · exact n9BlockP1K0B15
    · exact n9BlockP1K0B16
    · exact n9BlockP1K0B17
    · exact n9BlockP1K0B18
    · exact n9BlockP1K0B19
    · exact n9BlockP1K0B20
    · exact n9BlockP1K0B21
    · exact n9BlockP1K0B22
    · exact n9BlockP1K0B23
    · exact n9BlockP1K0B24
#print axioms rowProofP1K0
end LovaszMin.FourNineUnionCertificate
