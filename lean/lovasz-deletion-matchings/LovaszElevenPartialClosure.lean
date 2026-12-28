import LovaszElevenGroupCheck
namespace LovaszMin.ElevenPartialClosure
open ElevenMasks ElevenFiniteSemantics ElevenGroupCheck

def Closed (E:List Edge)(P:Array Nat) : Prop := 0∈P.toList ∧
  ∀ m∈P.toList,∀ k e,E[k]?=some e→(∀ x∈readMask m E,disjointEdge e x=true)→m|||2^k∈P.toList

theorem mask_insert (E:List Edge)(hn:E.Nodup)(l:List Edge){e:Edge}{k:Nat}(hk:E[k]?=some e) :
    maskFor (fun x=>(e::l).contains x) E=maskFor (fun x=>l.contains x) E ||| 2^k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,maskFor_bit,maskFor_bit,Nat.testBit_two_pow]
  by_cases hj:j=k
  · subst j;simp [hk]
  · have hne:k≠j:=Ne.symm hj
    cases h:E[j]? with
    | none=>simp [hne]
    | some b=>
      have heb:e≠b:=by
        intro he
        have heq:E[k]?=E[j]?:=by rw [h,hk,he]
        have hk':k<E.length:=(List.getElem?_eq_some_iff.mp hk).choose
        exact hne (hn.eq_of_getElem?_eq hk' heq)
      simp [hne,heb,heb.symm]

theorem allPartial_closed (E:List Edge)(P:Array Nat)(hn:E.Nodup)(hc:Closed E P)
    (es:List Edge)(hs:∀ x∈es,x∈E) : ∀ l∈allPartial es,maskFor (fun x=>l.contains x) E∈P.toList := by
  induction es with
  | nil =>
    intro l hl
    have h:l=[]:=by simpa [allPartial] using hl
    subst l
    have he:maskFor (fun x=>([]:List Edge).contains x) E=0:=by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [maskFor_bit]
      cases E[j]? <;> simp
    rw [he]; exact hc.1
  | cons e es ih=>
    intro l hl
    simp only [allPartial,List.mem_append,List.mem_map,List.mem_filter] at hl
    have hsub:∀ x∈es,x∈E:=fun x hx=>hs x (by simp [hx])
    rcases hl with hl|⟨ls,⟨hL,hD⟩,rfl⟩
    · exact ih hsub l hl
    · have hm:=ih hsub ls hL
      have hmem:e∈E:=hs e (by simp)
      obtain ⟨k,hk⟩:=List.mem_iff_getElem?.mp hmem
      rw [mask_insert E hn ls hk]
      apply hc.2 _ hm k e hk
      intro x hx
      have hx':x∈ls:=by simpa using (readMask_encode (fun x=>ls.contains x) E x).mp hx |>.2
      exact List.all_eq_true.mp hD x hx'

theorem partial_closed_cover {E:List Edge}{P:Array Nat}(hn:E.Nodup)(hc:Closed E P) :
    ∀ m∈partialMasks E,m∈P.toList := by
  intro m hm
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hm
  exact allPartial_closed E P hn hc E (fun _ h=>h) l hl

def checkCloseRow (E:List Edge)(P:Array Nat)(i:Nat)(row:Array Nat) : Bool :=
  decide (i<P.size∧row.size=E.length) && (List.range E.length).all (fun k=>
    if (readMask P[i]! E).all (disjointEdge E[k]!) then
      let j:=row[k]!; decide (j<P.size)&&(P[j]! ==P[i]!|||2^k)
    else true)

theorem checkCloseRow_sound {E:List Edge}{P:Array Nat}{i:Nat}{row:Array Nat}
    (hr:checkCloseRow E P i row=true) {k:Nat}{e:Edge}(hk:E[k]?=some e)
    (he:∀ x∈readMask P[i]! E,disjointEdge e x=true) : P[i]!|||2^k∈P.toList := by
  have hkn:k<E.length:=(List.getElem?_eq_some_iff.mp hk).choose
  have hE:E[k]! =e:=List.getElem!_of_getElem? hk
  simp only [checkCloseRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hr
  have hrow:=hr.2 k hkn
  have htest:(readMask P[i]! E).all (disjointEdge E[k]!)=true:=by rw [hE];exact List.all_eq_true.mpr he
  rw [if_pos (show ∀ x∈readMask P[i]! E,disjointEdge E[k]! x=true from by simpa [hE] using he)] at hrow
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hrow
  have hmem:P[row[k]!]!∈P.toList:=by
    apply List.mem_iff_getElem?.mpr
    refine ⟨row[k]!,?_⟩
    have hArr:P[row[k]!]?=some P[row[k]!]!:=Array.getElem?_eq_some_iff.mpr ⟨hrow.1,(getElem!_pos P _ hrow.1).symm⟩
    simpa using hArr
  rwa [hrow.2] at hmem

theorem closed_from_rows {E:List Edge}{P:Array Nat}(hz:0∈P.toList)
    (h:∀ i<P.size,∃ row,checkCloseRow E P i row=true) : Closed E P := by
  refine ⟨hz,?_⟩
  intro m hm k e hk he
  obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp hm
  have hi':P[i]?=some m:=by simpa using hi
  have hp:i<P.size:=(Array.getElem?_eq_some_iff.mp hi').choose
  have heq:P[i]! =m:=by
    rw [getElem!_pos P i hp];exact (Array.getElem?_eq_some_iff.mp hi').choose_spec
  obtain ⟨row,hrow⟩:=h i hp
  have ht:=checkCloseRow_sound hrow hk (by simpa [heq] using he)
  simpa [heq] using ht

#print axioms partial_closed_cover
#print axioms closed_from_rows
end LovaszMin.ElevenPartialClosure
