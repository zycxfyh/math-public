import LovaszElevenRowSemantics
namespace LovaszMin.ElevenProfileBlocks
open ElevenPackedGroup ElevenAltSemantics ElevenResidualSemantics ElevenRowSemantics

def columnBlock (B:Table)(cols:Array Nat)(start count:Nat) : Bool :=
  (List.range' start count).all (checkColumn B cols)
def altBlock (s p:Bool)(B:Table)(cols:Array Nat)(alts:Array Alt)(start count:Nat) : Bool :=
  (List.range' start count).all (fun k=>checkAlt s p B cols alts[k]!)
def eligibilityBlock (s:Bool)(B:Table)(eligible:Array Nat)(al:Nat) : Bool :=
  (List.range 7).all (checkEligibility s B eligible al)
def residualBlock (s p:Bool)(A B:Table)(res:Array Residual)(start count:Nat) : Bool :=
  (List.range' start count).all (fun k=>checkResidual s p A B res[k]!)

theorem column_block_sound {B:Table}{cols:Array Nat}{start count:Nat}(h:columnBlock B cols start count=true)
    (k:Nat)(hk : start ≤ k ∧ k < start + count) : checkColumn B cols k=true := by
  simp only [columnBlock,List.all_eq_true,List.mem_range'] at h
  exact h k ⟨k-start,by omega,by omega⟩

theorem alt_block_sound {s p:Bool}{B:Table}{cols:Array Nat}{alts:Array Alt}{start count:Nat}(h:altBlock s p B cols alts start count=true)
    (k:Nat)(hk : start ≤ k ∧ k < start + count) : checkAlt s p B cols alts[k]! =true := by
  simp only [altBlock,List.all_eq_true,List.mem_range'] at h
  exact h k ⟨k-start,by omega,by omega⟩

theorem elig_block_sound {s:Bool}{B:Table}{eligible:Array Nat}{al:Nat}(h:eligibilityBlock s B eligible al=true)
    (ac:Nat)(ha:ac<7) : checkEligibility s B eligible al ac=true := by
  simp only [eligibilityBlock,List.all_eq_true,List.mem_range] at h
  exact h ac ha

theorem res_block_sound {s p:Bool}{A B:Table}{res:Array Residual}{start count:Nat}(h:residualBlock s p A B res start count=true)
    (k:Nat)(hk : start ≤ k ∧ k < start + count) : checkResidual s p A B res[k]! =true := by
  simp only [residualBlock,List.all_eq_true,List.mem_range'] at h
  exact h k ⟨k-start,by omega,by omega⟩

#print axioms column_block_sound
#print axioms alt_block_sound
#print axioms res_block_sound
end LovaszMin.ElevenProfileBlocks
