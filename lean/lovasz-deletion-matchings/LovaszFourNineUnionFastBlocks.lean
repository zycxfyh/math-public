import LovaszFourNineUnionReduction

namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics FourNineUnionFast
open Classical
noncomputable section

def fastFourthCheck (a b c : Index) (rows : Array Reject) : Bool :=
  decide (rows.size=105) && (List.finRange 105).all (fun d=>
    fastCheck 4 (selected a b c d) (rows.getD d.val (.degree 0)))

theorem fastFourth_to_checked {a b c : Index} {rows : Array Reject}
    (h : fastFourthCheck a b c rows=true) : fourthCheck a b c rows=true := by
  have h' := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h'.1,List.all_eq_true.mpr ?_⟩
  intro d hd
  exact fastCheck_sound (List.all_eq_true.mp h'.2 d hd)

def fastTripleCheck (a b c : Index) : TripleCert→Bool
  | .early r => fastCheck 3 (selected a b c 0) r
  | .completions rows => fastFourthCheck a b c rows

theorem fastTriple_to_checked {a b c : Index} {t : TripleCert}
    (h : fastTripleCheck a b c t=true) : tripleCheck a b c t=true := by
  cases t with
  | early r => exact fastCheck_sound h
  | completions rows => exact fastFourth_to_checked h

def fastBlock (a b : Index) (cs : List Index) : SecondCert→Bool
  | .early r => fastCheck 2 (selected a b 0 0) r
  | .triples rows => decide (rows.size=105) &&
      cs.all (fun c=>fastTripleCheck a b c (rows.getD c.val (.early (.degree 0))))

theorem block_sound {a b : Index} {cs : List Index} {t : SecondCert}
    (h : fastBlock a b cs t=true) {c : Index} (hc : c∈cs) (d : Index) :
    ∃ n r,FourNineUnionSemantics.check n (selected a b c d) r=true := by
  cases t with
  | early r =>
    have h' : secondCheck a b (.early r)=true := fastCheck_sound h
    exact second_sound h' c d
  | triples rows =>
    have hi := Bool.and_eq_true_iff.mp h
    exact triple_sound (fastTriple_to_checked (List.all_eq_true.mp hi.2 c hc)) d

def RejectsSecond (a b : Index) : Prop :=
  ∀ c d : Index,∃ n r,FourNineUnionSemantics.check n (selected a b c d) r=true

theorem covered_second_sound {a b : Index} {t : SecondCert} {blocks : List (List Index)}
    (hCover : ∀ c : Index,c∈blocks.flatten)
    (hCheck : ∀ cs∈blocks,fastBlock a b cs t=true) :
    RejectsSecond a b := by
  intro c d
  obtain ⟨cs,hcs,hc⟩ := List.mem_flatten.mp (hCover c)
  exact block_sound (hCheck cs hcs) hc d

#print axioms covered_second_sound
end
end LovaszMin.FourNineUnionCertificate
