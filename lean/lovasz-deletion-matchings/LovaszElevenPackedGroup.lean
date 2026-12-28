import LovaszElevenPartialClosure
namespace LovaszMin.ElevenPackedGroup
open ElevenCount ElevenParity ElevenMasks ElevenFiniteSemantics ElevenCandidateSemantics ElevenPartialClosure

/-- 128 native Nat fields per chunk. A lookup is one array index and two
primitive bit operations, not reconstruction of a several-thousand-element array. -/
structure Packed where
  size : Nat
  width : Nat
  chunks : Array Nat

def Packed.get (p:Packed)(k:Nat) : Nat :=
  (p.chunks[k/128]! >>> (p.width*(k%128))) &&& (2^p.width-1)

structure Table where
  s : Bool
  p : Bool
  c : Bool
  parts : Array Nat
  good : Packed
  bad : Packed

def Table.entry (t:Table)(k:Nat) : ElevenGroupCheck.Candidate :=
  let a:=t.good.get k
  ⟨a &&& (2^21-1),(a >>> 21) &&& 3,a >>> 23⟩
def Table.total (t:Table) : Nat := t.good.size+t.bad.size
def Table.lookup (t:Table)(k:Nat) : Nat := if k<t.good.size then (t.entry k).mask else t.bad.get (k-t.good.size)
def checkPairRow (t:Table)(i:Nat)(row:Array Nat) : Bool := decide (i<t.parts.size∧row.size=t.parts.size) &&
  (List.range t.parts.size).all (fun j=>let k:=row[j]!;decide (k<t.total) && (t.lookup k==(t.parts[i]!|||t.parts[j]!)))
def checkGood (t:Table)(start count:Nat) : Bool := (List.range' start count).all (fun k=>let x:=t.entry k;
  (groupLow t.s t.p t.c x.mask==x.low)&&(groupCount t.s t.p t.c x.mask==x.count))
def checkBad (t:Table)(start count:Nat) : Bool := (List.range' start count).all (fun k=> !(groupOK t.s t.p t.c (t.bad.get k)))

structure Certified (t:Table) : Prop where
  partialOK : Closed (groupEdges t.s t.p t.c) t.parts
  pairs : ∀ i<t.parts.size,∀ j<t.parts.size,∃ k<t.total,t.lookup k = t.parts[i]!|||t.parts[j]!
  goodStats : ∀ k<t.good.size,groupLow t.s t.p t.c (t.entry k).mask=(t.entry k).low ∧
    groupCount t.s t.p t.c (t.entry k).mask=(t.entry k).count
  badInvalid : ∀ k<t.bad.size,groupOK t.s t.p t.c (t.bad.get k) =false

theorem partial_index {t:Table}(h:Closed (groupEdges t.s t.p t.c) t.parts){m:Nat}(hm:m∈partialMasks (groupEdges t.s t.p t.c)) :
    ∃ i<t.parts.size,t.parts[i]! =m := by
  have hmem := partial_closed_cover (groups_order t.s t.p t.c).1 h m hm
  obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp hmem
  have hi':t.parts[i]?=some m:=by simpa using hi
  have hn:i<t.parts.size:=Array.getElem?_eq_some_iff.mp hi' |>.choose
  refine ⟨i,hn,?_⟩
  have hEq:=Array.getElem?_eq_some_iff.mp hi' |>.choose_spec
  rw [getElem!_pos t.parts i hn]; exact hEq

theorem pairrow_sound {t:Table}{i:Nat}{row:Array Nat}(h:checkPairRow t i row=true) :
    ∀ j<t.parts.size,∃ k<t.total,t.lookup k=t.parts[i]!|||t.parts[j]! := by
  simp only [checkPairRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  intro j hj
  obtain ⟨h1,h2⟩:=h.2 j hj
  exact ⟨row[j]!,h1,h2⟩

theorem good_sound {t:Table}{start count:Nat}(h:checkGood t start count=true) (k:Nat)(hk:start≤k∧k<start+count) :
    groupLow t.s t.p t.c (t.entry k).mask=(t.entry k).low∧groupCount t.s t.p t.c (t.entry k).mask=(t.entry k).count := by
  simp only [checkGood,List.all_eq_true,List.mem_range',Bool.and_eq_true,beq_iff_eq] at h
  exact h k ⟨k-start,by omega,by omega⟩

theorem bad_sound {t:Table}{start count:Nat}(h:checkBad t start count=true) (k:Nat)(hk:start≤k∧k<start+count) :
    groupOK t.s t.p t.c (t.bad.get k) =false := by
  simp only [checkBad,List.all_eq_true,List.mem_range',Bool.not_eq_true] at h
  have hh:=h k ⟨k-start,by omega,by omega⟩; cases he:groupOK t.s t.p t.c (t.bad.get k) <;> simp_all

theorem group_candidate {t:Table}(h:Certified t){m:Nat}
    (hm:∃ x∈partialMasks (groupEdges t.s t.p t.c),∃ y∈partialMasks (groupEdges t.s t.p t.c),m=x|||y)
    (hok:groupOK t.s t.p t.c m=true) :
    ∃ i<t.good.size,(t.entry i).mask=m∧(t.entry i).low=groupLow t.s t.p t.c m∧(t.entry i).count=groupCount t.s t.p t.c m := by
  obtain ⟨x,hx,y,hy,rfl⟩:=hm
  obtain ⟨i,hi,he⟩:=partial_index h.partialOK hx
  obtain ⟨j,hj,hf⟩:=partial_index h.partialOK hy
  obtain ⟨k,hk,hl⟩:=h.pairs i hi j hj
  rw [he,hf] at hl
  by_cases hgood:k<t.good.size
  · have hEq:(t.entry k).mask=x|||y:=by simpa [Table.lookup,hgood] using hl
    obtain ⟨hL,hC⟩:=h.goodStats k hgood
    exact ⟨k,hgood,hEq,hEq▸hL.symm,hEq▸hC.symm⟩
  · have hb:k-t.good.size<t.bad.size:=by unfold Table.total at hk;omega
    have hEq:t.bad.get (k-t.good.size) =x|||y:=by simpa [Table.lookup,hgood] using hl
    have hn:=h.badInvalid (k-t.good.size) hb
    rw [hEq,hok] at hn
    contradiction

#print axioms group_candidate
#print axioms pairrow_sound
end LovaszMin.ElevenPackedGroup
