import LovaszElevenFastStats
namespace LovaszMin.ElevenAltSemantics
open ElevenCount ElevenParity ElevenNormalized ElevenMasks ElevenFiniteSemantics ElevenPackedGroup FourGenericPrune
open FourNineUnionFast (bitUnion bitUnion_bit)

def subsetBits (a b:Nat) : Bool := (a&&&b)==a

theorem subsetBits_sound {a b:Nat}(h:subsetBits a b=true) (k:Nat)(hk:a.testBit k=true) : b.testBit k=true := by
  have he: a&&&b=a:=beq_iff_eq.mp h
  have hp:=congrArg (fun x=>x.testBit k) he
  simpa [Nat.testBit_and,hk] using hp

theorem readMask_subset {E:List Edge}{a b:Nat}(h:∀ k<E.length,a.testBit k=true→b.testBit k=true) :
    ∀ e∈readMask a E,e∈readMask b E := by
  intro e he
  obtain ⟨k,hk,hbit⟩:=readMask_mem.mp he
  exact readMask_mem.mpr ⟨k,hk,h k (List.getElem?_eq_some_iff.mp hk).choose hbit⟩

theorem concrete_mono {s p:Bool}{a b A B:Nat}
    (ha:∀ k<(groupEdges s p false).length,a.testBit k=true→A.testBit k=true)
    (hb:∀ k<(groupEdges s p true).length,b.testBit k=true→B.testBit k=true) :
    ∀ u v,(concrete s p a b).adj u v=true→(concrete s p A B).adj u v=true := by
  intro u v huv
  unfold concrete at huv ⊢
  rw [graph_adj_exact,List.mem_append,List.mem_append] at huv ⊢
  rcases huv with ⟨hn,hbase|he|he⟩
  · exact ⟨hn,Or.inl hbase⟩
  · refine ⟨hn,Or.inr (Or.inl ?_)⟩
    rcases he with he|he
    · exact Or.inl (readMask_subset ha _ he)
    · exact Or.inr (readMask_subset hb _ he)
  · refine ⟨hn,Or.inr (Or.inr ?_)⟩
    rcases he with he|he
    · exact Or.inl (readMask_subset ha _ he)
    · exact Or.inr (readMask_subset hb _ he)

structure Alt where
  a : Nat
  b : Nat
  c : Bool
  mateCode : Nat
  bmask : Nat
  deriving Inhabited

def mateAt (x:Nat)(v:W) : W := ⟨((x >>> (4*v.val))&&&15)%11,by omega⟩
def checkAltMatching (s p:Bool)(a:Alt) : Bool :=
  matchingB (concrete s p a.a a.b) (some (root s a.c)) (mateAt a.mateCode) &&
  (List.finRange 11).any (fun v=>mateAt a.mateCode v != baseMate s a.c v)

theorem alt_matching_reject {s p:Bool}{a:Alt}{A B:Nat}{G:Graph 11}{r:Test→W}{M:Test→W→W}
    (h:Normalized s p G r M)(he:G=concrete s p A B)(hc:checkAltMatching s p a=true)
    (ha:subsetBits a.a A=true)(hb:∀ k<(groupEdges s p true).length,a.b.testBit k=true→B.testBit k=true) : False := by
  simp only [checkAltMatching,Bool.and_eq_true,List.any_eq_true,List.mem_finRange,bne_iff_ne,true_and] at hc
  obtain ⟨v,hv⟩ := hc.2
  have hm:Matching G (some (root s a.c)) (mateAt a.mateCode):=by
    rw [he]
    exact matching_mono (concrete_mono (fun k _=>subsetBits_sound ha k) hb) ((matchingB_iff _ _ _).mp hc.1)
  exact hv (congrArg (fun f=>f v) (h.uniqueBase a.c _ hm))

def checkColumn (B:Table)(cols:Array Nat)(k:Nat) : Bool := (List.range B.good.size).all (fun j=>
   cols[k]!.testBit j == (B.entry j).mask.testBit k)

def columnMeet (B:Table)(cols:Array Nat)(eLength mask:Nat) : Nat :=
  ((List.range eLength).filter (fun k=>mask.testBit k)).foldr (fun k v=>cols[k]!&&&v) (2^B.good.size-1)

def checkAlt (s p:Bool)(B:Table)(cols:Array Nat)(a:Alt) : Bool :=
  checkAltMatching s p a && (a.bmask==columnMeet B cols (groupEdges s p true).length a.b)

theorem foldAnd_member (cols:Array Nat)(ls:List Nat)(z j k:Nat)(hk:k∈ls)
    (h: (ls.foldr (fun i v=>cols[i]!&&&v) z).testBit j=true) : cols[k]!.testBit j=true := by
  induction ls with
  | nil=>simp at hk
  | cons x xs ih=>
    simp only [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true] at h
    rcases List.mem_cons.mp hk with (rfl|hk)
    · exact h.1
    · exact ih hk h.2

theorem column_check_sound {B:Table}{cols:Array Nat}{k j:Nat}(h:checkColumn B cols k=true)(hj:j<B.good.size) :
    cols[k]!.testBit j=(B.entry j).mask.testBit k := by
  simp only [checkColumn,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact h j hj

theorem alt_mask_sound {s p:Bool}{B:Table}{cols:Array Nat}{a:Alt}{j:Nat}
    (hc:checkAlt s p B cols a=true) (hcols:∀ k<(groupEdges s p true).length,checkColumn B cols k=true)
    (hj:j<B.good.size)(hbit:a.bmask.testBit j=true) : ∀ k<(groupEdges s p true).length,a.b.testBit k=true→(B.entry j).mask.testBit k=true := by
  simp only [checkAlt,Bool.and_eq_true,beq_iff_eq] at hc
  rw [hc.2] at hbit
  intro k hk hmask
  have hm:k∈(List.range (groupEdges s p true).length).filter (fun k=>a.b.testBit k):=by simp [hk,hmask]
  have ht:=foldAnd_member cols _ _ j k hm hbit
  rw [column_check_sound (hcols k hk) hj] at ht
  exact ht

#print axioms concrete_mono
#print axioms alt_matching_reject
#print axioms alt_mask_sound
end LovaszMin.ElevenAltSemantics
