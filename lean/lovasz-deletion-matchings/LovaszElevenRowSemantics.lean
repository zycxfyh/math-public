import LovaszElevenResidualSemantics
namespace LovaszMin.ElevenRowSemantics
open ElevenCount ElevenParity ElevenNormalized ElevenMasks ElevenFiniteSemantics ElevenCandidateSemantics ElevenPackedGroup ElevenAltSemantics ElevenResidualSemantics
open FourNineUnionFast (bitUnion bitUnion_bit)

structure Row where
  altCode : Nat
  altCount : Nat
  resCode : Nat
  resCount : Nat
  deriving Inhabited

def ids (code count:Nat) : List Nat := (List.range count).map (fun i=>(code >>> (8*i))&&&255)
def Row.alts (r:Row) : List Nat := ids r.altCode r.altCount
def Row.rest (r:Row) : List Nat := ids r.resCode r.resCount

def checkEligibility (s:Bool)(B:Table)(eligible:Array Nat)(al ac:Nat) : Bool :=
  (List.range B.good.size).all (fun j=> let b:=B.entry j;
    eligible[7*al+ac]!.testBit j == candidateOK s al ac b.low b.count)

def checkRow (A B:Table)(alts:Array Alt)(eligible:Array Nat)(res:Array Residual)(i:Nat)(r:Row) : Bool :=
  let a:=A.entry i
  decide (i<A.good.size∧a.low<3∧a.count<7) &&
  (r.alts.all (fun k=>decide (k<alts.size)&&subsetBits alts[k]!.a a.mask)) &&
  (r.rest.all (fun k=>decide (k<res.size∧res[k]!.ai=i∧res[k]!.bi<B.good.size))) &&
  subsetBits eligible[7*a.low+a.count]! (bitUnion ((r.alts.map (fun k=>alts[k]!.bmask))++(r.rest.map (fun k=>2^res[k]!.bi))))

def checkRowBlock (A B:Table)(alts:Array Alt)(eligible:Array Nat)(res:Array Residual)(start:Nat)(rows:Array Row) : Bool :=
  (List.range rows.size).all (fun k=>checkRow A B alts eligible res (start+k) rows[k]!)

theorem row_block_sound {A B:Table}{alts:Array Alt}{eligible:Array Nat}{res:Array Residual}{start:Nat}{rows:Array Row}
    (h:checkRowBlock A B alts eligible res start rows=true)(i:Nat)(hi : start ≤ i ∧ i < start + rows.size) :
    ∃ row,checkRow A B alts eligible res i row=true := by
  simp only [checkRowBlock,List.all_eq_true,List.mem_range] at h
  have hh:=h (i-start) (by omega)
  exact ⟨rows[i-start]!,by rwa [show start+(i-start)=i by omega] at hh⟩

structure CertifiedRows (s p:Bool)(A B:Table)(alts:Array Alt)(cols eligible:Array Nat)(res:Array Residual) : Prop where
  columns : ∀ k<(groupEdges s p true).length,checkColumn B cols k=true
  alternatives : ∀ k<alts.size,checkAlt s p B cols alts[k]! =true
  eligibility : ∀ al<3,∀ ac<7,checkEligibility s B eligible al ac=true
  residuals : ∀ k<res.size,checkResidual s p A B res[k]! =true
  rows : ∀ i<A.good.size,∃ row,checkRow A B alts eligible res i row=true

theorem eligibility_sound {s:Bool}{B:Table}{eligible:Array Nat}{al ac j:Nat}
    (h:checkEligibility s B eligible al ac=true)(hj:j<B.good.size):
    eligible[7*al+ac]!.testBit j=candidateOK s al ac (B.entry j).low (B.entry j).count := by
  simp only [checkEligibility,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  exact h j hj

theorem row_reject {s p:Bool}{A B:Table}{alts:Array Alt}{cols eligible:Array Nat}{res:Array Residual}
    (cert:CertifiedRows s p A B alts cols eligible res)
    {G:Graph 11}{q:Test→W}{M:Test→W→W}(h:Normalized s p G q M)
    {i j:Nat}(hi:i<A.good.size)(hj:j<B.good.size)
    (he:G=concrete s p (A.entry i).mask (B.entry j).mask)
    (hc:candidateOK s (A.entry i).low (A.entry i).count (B.entry j).low (B.entry j).count=true) : False := by
  obtain ⟨row,hrow⟩:=cert.rows i hi
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hrow
  have hE:=eligibility_sound (cert.eligibility _ hrow.1.1.1.2.1 _ hrow.1.1.1.2.2) hj
  rw [hc] at hE
  have hbits:=subsetBits_sound hrow.2 j hE
  rw [bitUnion_bit] at hbits
  obtain ⟨n,hn,hb⟩:=List.any_eq_true.mp hbits
  rcases List.mem_append.mp hn with hn|hn
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hn
    obtain ⟨hK,hfit⟩:=hrow.1.1.2 k hk
    have ha:=cert.alternatives k hK
    have hbfit:=alt_mask_sound ha cert.columns hj hb
    have hmatch:checkAltMatching s p alts[k]! =true:=by
      simp only [checkAlt,Bool.and_eq_true] at ha
      exact ha.1
    exact alt_matching_reject h he hmatch hfit hbfit
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hn
    obtain ⟨hK,hI,hJ⟩:=hrow.1.2 k hk
    have hJ':res[k]!.bi=j:=by simpa [Nat.testBit_two_pow] using hb
    have hr:=cert.residuals k hK
    exact residual_reject h (by simpa [hI,hJ'] using he) hr

theorem profile_reject {s p:Bool}{A B:Table}{alts:Array Alt}{cols eligible:Array Nat}{res:Array Residual}
    (hA:A.s=s∧A.p=p∧A.c=false)(hB:B.s=s∧B.p=p∧B.c=true)
    (cA:Certified A)(cB:Certified B)(cert:CertifiedRows s p A B alts cols eligible res)
    {G:Graph 11}{q:Test→W}{M:Test→W→W}(h:Normalized s p G q M) : False := by
  obtain ⟨i,hi,hAm,hAl,hAc⟩:=group_candidate cA (m:=groupMask G s p false)
    (by simpa [hA.1,hA.2.1,hA.2.2] using group_union h false)
    (by simpa [hA.1,hA.2.1,hA.2.2] using group_ok_actual (c:=false) h)
  obtain ⟨j,hj,hBm,hBl,hBc⟩:=group_candidate cB (m:=groupMask G s p true)
    (by simpa [hB.1,hB.2.1,hB.2.2] using group_union h true)
    (by simpa [hB.1,hB.2.1,hB.2.2] using group_ok_actual (c:=true) h)
  have hEq:G=concrete s p (A.entry i).mask (B.entry j).mask:=by rw [hAm,hBm]; exact (reconstruct h).symm
  have hcompat:candidateOK s (A.entry i).low (A.entry i).count (B.entry j).low (B.entry j).count=true:=by
    rw [hAl,hAc,hBl,hBc,hA.1,hA.2.1,hA.2.2,hB.1,hB.2.1,hB.2.2]
    exact compatibility_actual h
  exact row_reject cert h hi hj hEq hcompat

#print axioms row_block_sound
#print axioms row_reject
#print axioms profile_reject
end LovaszMin.ElevenRowSemantics
