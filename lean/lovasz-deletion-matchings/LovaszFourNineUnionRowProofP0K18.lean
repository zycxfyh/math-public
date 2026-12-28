import LovaszFourNineUnionBlockP0K18B0
import LovaszFourNineUnionBlockP0K18B1
import LovaszFourNineUnionBlockP0K18B2
import LovaszFourNineUnionBlockP0K18B3
import LovaszFourNineUnionBlockP0K18B4
import LovaszFourNineUnionBlockP0K18B5
import LovaszFourNineUnionBlockP0K18B6
import LovaszFourNineUnionBlockP0K18B7
import LovaszFourNineUnionBlockP0K18B8
import LovaszFourNineUnionBlockP0K18B9
import LovaszFourNineUnionBlockP0K18B10
import LovaszFourNineUnionBlockP0K18B11
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF
theorem rowProofP0K18 : RejectsSecond 33 18 := by
  let blocks : List (List Index) := [[0,1,2,3,4,5,6,7,8,9],[10,11,12,13,14,15],[16,17,18,19,20,21],[22,23],[24,25,26],[27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43],[44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64],[65,66,67,68,69,70,71,72,73,74,75,76,77,78],[79,80,81,82,83,84,85,86,87,88],[89,90,91,92,93],[94,95,96,97,98,99,100,101,102,103],[104]]
  apply covered_second_sound (t:=n9RowP0K18) (blocks:=blocks)
  · intro c
    revert c
    decide +kernel
  · intro cs hc
    simp only [blocks,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact n9BlockP0K18B0
    · exact n9BlockP0K18B1
    · exact n9BlockP0K18B2
    · exact n9BlockP0K18B3
    · exact n9BlockP0K18B4
    · exact n9BlockP0K18B5
    · exact n9BlockP0K18B6
    · exact n9BlockP0K18B7
    · exact n9BlockP0K18B8
    · exact n9BlockP0K18B9
    · exact n9BlockP0K18B10
    · exact n9BlockP0K18B11
#print axioms rowProofP0K18
end LovaszMin.FourNineUnionCertificate
