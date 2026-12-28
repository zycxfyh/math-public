import LovaszElevenPackedBlocks
namespace LovaszMin.ElevenPackedUpper
open ElevenPackedGroup

def checkUpperRow (t:Table)(i:Nat)(row:Array Nat) : Bool :=
  decide (i<t.parts.size∧row.size=t.parts.size-i) &&
  let a:=t.parts[i]!
  ((t.parts.toList.drop i).zip row.toList).all (fun (b,k)=>decide (k<t.total)&&(t.lookup k==a|||b))
def checkUpperBlock (t:Table)(start:Nat)(rows:Array (Array Nat)) : Bool :=
  (List.range rows.size).all (fun k=>checkUpperRow t (start+k) rows[k]!)

theorem upperrow_sound {t:Table}{i:Nat}{row:Array Nat}(h:checkUpperRow t i row=true):
    ∀ j, i≤j→j<t.parts.size→∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]! := by
  simp only [checkUpperRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  intro j hij hj
  let z:=j-i
  have hz:z<row.size:=by omega
  have hj':t.parts.toList[j]?=some t.parts[j]!:=by
    have hh:t.parts[j]?=some t.parts[j]!:=Array.getElem?_eq_some_iff.mpr ⟨hj,(getElem!_pos t.parts _ hj).symm⟩
    simpa using hh
  have hz':row.toList[z]?=some row[z]!:=by
    have hh:row[z]?=some row[z]!:=Array.getElem?_eq_some_iff.mpr ⟨hz,(getElem!_pos row _ hz).symm⟩
    simpa using hh
  have hm:(t.parts[j]!,row[z]!)∈(t.parts.toList.drop i).zip row.toList:=by
    apply List.mem_iff_getElem?.mpr
    refine ⟨z,List.getElem?_zip_eq_some.mpr ?_⟩
    exact ⟨by rw [List.getElem?_drop,show i+z=j by omega];exact hj',hz'⟩
  have hrow:=h.2 _ hm
  exact ⟨row[z]!,hrow.1,hrow.2⟩

theorem upperblock_sound {t:Table}{start:Nat}{rows:Array (Array Nat)}(h:checkUpperBlock t start rows=true)
    (i:Nat)(hi : start ≤ i ∧ i < start + rows.size) :∀ j,i≤j→j<t.parts.size→∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]! := by
  simp only [checkUpperBlock,List.all_eq_true,List.mem_range] at h
  have hh:=h (i-start) (by omega)
  rw [show start+(i-start)=i by omega] at hh
  exact upperrow_sound hh

theorem pairs_from_upper {t:Table}(h:∀ i<t.parts.size,∀ j,i≤j→j<t.parts.size→∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]!) :
    ∀ i<t.parts.size,∀ j<t.parts.size,∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]! := by
  intro i hi j hj
  rcases Nat.le_total i j with he|he
  · exact h i hi j he hj
  · obtain ⟨k,hk,hEq⟩:=h j hj i he hi
    exact ⟨k,hk,hEq.trans (Nat.or_comm _ _)⟩

#print axioms upperrow_sound
#print axioms pairs_from_upper
end LovaszMin.ElevenPackedUpper
