import LovaszFourNineUnionBlockP0K33B0
import LovaszFourNineUnionBlockP0K33B1
import LovaszFourNineUnionBlockP0K33B2
import LovaszFourNineUnionBlockP0K33B3
import LovaszFourNineUnionBlockP0K33B4
import LovaszFourNineUnionBlockP0K33B5
import LovaszFourNineUnionBlockP0K33B6
import LovaszFourNineUnionBlockP0K33B7
import LovaszFourNineUnionBlockP0K33B8
import LovaszFourNineUnionBlockP0K33B9
import LovaszFourNineUnionBlockP0K33B10
import LovaszFourNineUnionBlockP0K33B11
import LovaszFourNineUnionBlockP0K33B12
import LovaszFourNineUnionBlockP0K33B13
import LovaszFourNineUnionBlockP0K33B14
import LovaszFourNineUnionBlockP0K33B15
import LovaszFourNineUnionBlockP0K33B16
import LovaszFourNineUnionBlockP0K33B17
import LovaszFourNineUnionBlockP0K33B18
import LovaszFourNineUnionBlockP0K33B19
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF
theorem rowProofP0K33 : RejectsSecond 33 33 := by
  let blocks : List (List Index) := [[0,1,2,3],[4,5,6,7,8,9],[10,11,12],[13,14,15],[16,17,18,19,20,21],[22,23],[24,25,26,27,28,29,30],[31,32,33,34,35,36],[37,38],[39,40,41],[42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58],[59,60,61,62,63],[64,65,66,67,68,69,70],[71,72,73,74],[75,76,77,78,79],[80,81,82,83,84,85,86],[87,88,89],[90,91,92,93,94],[95,96,97,98,99,100,101],[102,103,104]]
  apply covered_second_sound (t:=n9RowP0K33) (blocks:=blocks)
  · intro c
    revert c
    decide +kernel
  · intro cs hc
    simp only [blocks,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9BlockP0K33B0
    · exact n9BlockP0K33B1
    · exact n9BlockP0K33B2
    · exact n9BlockP0K33B3
    · exact n9BlockP0K33B4
    · exact n9BlockP0K33B5
    · exact n9BlockP0K33B6
    · exact n9BlockP0K33B7
    · exact n9BlockP0K33B8
    · exact n9BlockP0K33B9
    · exact n9BlockP0K33B10
    · exact n9BlockP0K33B11
    · exact n9BlockP0K33B12
    · exact n9BlockP0K33B13
    · exact n9BlockP0K33B14
    · exact n9BlockP0K33B15
    · exact n9BlockP0K33B16
    · exact n9BlockP0K33B17
    · exact n9BlockP0K33B18
    · exact n9BlockP0K33B19
#print axioms rowProofP0K33
end LovaszMin.FourNineUnionCertificate
