import LovaszElevenPackedGroup
namespace LovaszMin.ElevenPackedBlocks
open ElevenPackedGroup ElevenPartialClosure ElevenMasks

def checkCloseBlock (t:Table)(start:Nat)(rows:Array (Array Nat)) : Bool :=
  (List.range rows.size).all (fun k=>checkCloseRow (groupEdges t.s t.p t.c) t.parts (start+k) rows[k]!)
def checkPairBlock (t:Table)(start:Nat)(rows:Array (Array Nat)) : Bool :=
  (List.range rows.size).all (fun k=>checkPairRow t (start+k) rows[k]!)

theorem close_block_sound {t:Table}{start:Nat}{rows:Array (Array Nat)}(h:checkCloseBlock t start rows=true)
    (i:Nat)(hi : start ≤ i ∧ i < start + rows.size) : ∃ row,checkCloseRow (groupEdges t.s t.p t.c) t.parts i row=true := by
  simp only [checkCloseBlock,List.all_eq_true,List.mem_range] at h
  have he:start+(i-start)=i:=by omega
  have hh:=h (i-start) (by omega)
  exact ⟨rows[i-start]!,by rwa [he] at hh⟩

theorem pair_block_sound {t:Table}{start:Nat}{rows:Array (Array Nat)}(h:checkPairBlock t start rows=true)
    (i:Nat)(hi : start ≤ i ∧ i < start + rows.size) : ∀ j<t.parts.size,∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]! := by
  simp only [checkPairBlock,List.all_eq_true,List.mem_range] at h
  have he:start+(i-start)=i:=by omega
  have hh:=h (i-start) (by omega)
  rw [he] at hh
  exact pairrow_sound hh

#print axioms close_block_sound
#print axioms pair_block_sound
end LovaszMin.ElevenPackedBlocks
