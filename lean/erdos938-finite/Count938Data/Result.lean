import Count938Data.CountB000
import Count938Data.CountB001
import Count938Data.CountB002
import Count938Data.CountB003
import Count938Data.CountB004
import Count938Data.CountB005
import Count938Data.CountB006
import Count938Data.CountB007
import Count938Data.CountB008
import Count938Data.CountB009
import Count938Data.CountB010
import Count938Data.CountB011
import Count938Data.CountB012
import Count938Data.CountB013
import Count938Data.CountB014
import Count938Data.CountB015
import Count938Data.CountB016
import Count938Data.CountB017
import Count938Data.CountB018
import Count938Data.CountB019
import Count938Data.CountB020
import Count938Data.CountB021
import Count938Data.CountB022
import Count938Data.CountB023
import Count938Data.CountB024
import Count938Data.CountA000
import Count938Data.CountA001
import Count938Data.CountA002
import Count938Data.CountA003
import Count938Data.CountA004
import Count938Data.CountA005
import Count938Data.CountA006
import Count938Data.CountA007
import Count938Data.CountA008
import Count938Data.CountA009
import Count938Data.CountA010
import Count938Data.CountA011
import Count938Data.CountA012
import Count938Data.CountA013
import Count938Data.CountA014
import Count938Data.CountA015
import Count938Data.CountA016
import Count938Data.CountA017
import Count938Data.CountA018
import Count938Data.CountA019
import Count938Data.CountA020
import Count938Data.CountA021
import Count938Data.CountA022
import Count938Data.CountA023
import Count938Data.CountA024
import Count938Data.CountA025
import Lean938Data.Tree
namespace Erdos938Finite.CountData
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
open Erdos938Finite.Data
def bFull : CountedSegment .b 1 6309 341212 := (CountedSegment.join (CountedSegment.join (CountedSegment.join (CountedSegment.join CountB000 (CountedSegment.join CountB001 CountB002)) (CountedSegment.join CountB003 (CountedSegment.join CountB004 CountB005))) (CountedSegment.join (CountedSegment.join CountB006 (CountedSegment.join CountB007 CountB008)) (CountedSegment.join CountB009 (CountedSegment.join CountB010 CountB011)))) (CountedSegment.join (CountedSegment.join (CountedSegment.join CountB012 (CountedSegment.join CountB013 CountB014)) (CountedSegment.join CountB015 (CountedSegment.join CountB016 CountB017))) (CountedSegment.join (CountedSegment.join CountB018 (CountedSegment.join CountB019 CountB020)) (CountedSegment.join (CountedSegment.join CountB021 CountB022) (CountedSegment.join CountB023 CountB024)))))
def aFull : CountedSegment .a 1 6309 2324 := (CountedSegment.join (CountedSegment.join (CountedSegment.join (CountedSegment.join CountA000 (CountedSegment.join CountA001 CountA002)) (CountedSegment.join CountA003 (CountedSegment.join CountA004 CountA005))) (CountedSegment.join (CountedSegment.join CountA006 (CountedSegment.join CountA007 CountA008)) (CountedSegment.join (CountedSegment.join CountA009 CountA010) (CountedSegment.join CountA011 CountA012)))) (CountedSegment.join (CountedSegment.join (CountedSegment.join CountA013 (CountedSegment.join CountA014 CountA015)) (CountedSegment.join CountA016 (CountedSegment.join CountA017 CountA018))) (CountedSegment.join (CountedSegment.join CountA019 (CountedSegment.join CountA020 CountA021)) (CountedSegment.join (CountedSegment.join CountA022 CountA023) (CountedSegment.join CountA024 CountA025)))))
theorem finiteResult :
    ∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      (∀ n,n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ Powerful n) ∧
      (∀ x y z, 10000000000000000001≤x → z≤10001000000000000000 →
        NextPowerful x y → NextPowerful y z → x+z≠2*y) :=
  counted_complete tree treeOut treeReverse treeSize treeScan bFull aFull

theorem originalFiniteResult :
    (∃ xs : List ℕ, xs.length=343536 ∧ xs.Pairwise (·<·) ∧
      ∀ n, n∈xs ↔ 10000000000000000001≤n ∧ n≤10001000000000000000 ∧ OfficialPowerful n) ∧
    ∀ k : ℕ, 10000000000000000001 ≤ Nat.nth OfficialPowerful k →
      Nat.nth OfficialPowerful (k+2) ≤ 10001000000000000000 →
      Nat.nth OfficialPowerful k + Nat.nth OfficialPowerful (k+2) ≠
        2*Nat.nth OfficialPowerful (k+1) :=
  counted_original_nth tree treeOut treeReverse treeSize treeScan bFull aFull
#print axioms finiteResult
#print axioms originalFiniteResult
end Erdos938Finite.CountData
