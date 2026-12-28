import LovaszFourNineUnionFast
namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineUnionSemantics FourNinePairProfiles FourNineUnionFast
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem heavyFastProbe :
  (List.finRange 105).all (fun d =>
    fastCheck 4 (selected 33 68 71 d)
      ((#[.degree 8,.alt 1 65,.alt 0 35,.degree 2,.degree 2,.degree 2,.degree 5,.alt 0 86,.alt 0 38,.degree 5,.alt 0 40,.alt 0 41,.degree 5,.alt 0 43,.alt 0 89,.degree 8,.alt 1 6,.alt 0 35,.degree 8,.alt 1 6,.alt 0 35,.degree 5,.alt 0 68,.alt 0 68,.degree 5,.alt 0 83,.alt 0 82,.degree 5,.alt 0 83,.alt 0 97,.degree 8,.alt 0 6,.alt 0 6,.degree 8,.alt 1 33,.alt 0 35,.degree 2,.alt 0 40,.alt 0 43,.degree 2,.alt 0 86,.alt 0 89,.degree 2,.alt 0 38,.alt 0 41,.degree 8,.alt 0 6,.alt 0 6,.degree 8,.alt 1 71,.alt 0 35,.degree 8,.alt 0 68,.alt 0 68,.alt 1 48,.alt 0 82,.alt 0 83,.alt 0 35,.alt 0 86,.alt 0 83,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 0,.degree 5,.alt 0 6,.alt 0 6,.degree 2,.alt 0 86,.alt 0 89,.alt 0 48,.alt 0 53,.alt 0 58,.alt 0 68,.degree 2,.degree 5,.alt 0 80,.degree 2,.degree 5,.degree 5,.alt 0 6,.alt 0 6,.degree 2,.alt 0 38,.alt 0 41,.alt 0 35,.alt 0 53,.alt 0 56,.alt 0 65,.degree 2,.degree 5,.alt 0 80,.degree 2,.degree 5] : Array Reject).getD d.val (.degree 0))) = true := by
  rfl
#print axioms heavyFastProbe
end LovaszMin.FourNineUnionCertificate

