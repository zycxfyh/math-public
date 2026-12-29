import MatchLeafTerminal
namespace MatchingCount.DenseLeaf
open RankTwo.AnnZero.ExactCandidate SelectionLift

theorem median_legal {m : Nat} (hm : 3≤m) :
    ∃ p : Order m, Legal (medianKey hm) (some ((m+1)/4)) p := by
  let k:=medianKey hm
  let r:=(m+1)/4
  let s:=m-2*r
  have hsum:2*r+s=m:=by dsimp [r,s];omega
  have hM : M r s=Nat.choose m r*Nat.choose (m-r) s*2^s := by
    unfold M
    rw [hsum,show r+s=m-r by omega]
  have H:=legalSets_card_lower k r s (by dsimp [k,medianKey];omega)
  rw [← hM] at H
  have hpos : 0<M r s := by
    have F:=M_dense m hm
    by_contra hn
    have z : M r s=0:=by omega
    change 2^(2*m-1)<m*M r s at F
    simp [z] at F
  obtain ⟨B,hB⟩:=Finset.card_pos.mp (hpos.trans_le H)
  obtain ⟨p,hp⟩ := family_realize B k r
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2 (Finset.mem_filter.mp hB).2
  exact ⟨p,hp.1⟩

theorem median_worst_lower {m d W : Nat} (hm : 3≤m) (hd : LeastExponent m d)
    (hW : WorstExact (medianKey hm) W) :
    3*m-1-d≤W := by
  have hfeas:=median_legal hm
  obtain ⟨A,hA⟩:=exact_exists (medianKey hm) (some ((m+1)/4)) hfeas
  exact (median_path_exact_lower hm hd hA).trans
    (hW.2 ((m+1)/4) A hfeas hA)

theorem median_worst_lower_exists {m d : Nat} (hm : 3≤m) (hd : LeastExponent m d) :
    ∃ C W, PathExact (medianKey hm) none C ∧ WorstExact (medianKey hm) W ∧
      3*m-1-d≤W ∧ W≤C := by
  obtain ⟨C,W,hC,hW,hWC⟩:=worst_exact_exists (medianKey hm)
  exact ⟨C,W,hC,hW,median_worst_lower hm hd hW,hWC⟩

theorem eight_key_median_lower {C : Nat}
    (h : PathExact (medianKey (m:=4) (by decide)) (some 1) C) : 9≤C := by
  have hd : LeastExponent 4 2 := by
    refine ⟨by decide,?_⟩
    intro d h
    interval_cases d <;> decide
  exact median_path_exact_lower (m:=4) (by decide) hd h

theorem six_key_median_control : 6≤7 := by decide

theorem tiny_one_tag : (tags 1 0 1).card = 2 := by
  rw [tags_card]
  decide

theorem no_two_top_same_leaf {m : Nat} (k : Key m) (ann : Option Nat) (t : Tree m)
    (hc : Correct k ann [] t) (p q : Order m) (hp : Legal k ann p) (hq : Legal k ann q)
    (hne : top p k ≠ top q k) : address p t ≠ address q t :=
  fun h=>hne (same_address_top k ann t hc p q hp hq h)

#print axioms median_legal
#print axioms median_worst_lower
#print axioms median_worst_lower_exists
#print axioms eight_key_median_lower
#print axioms tiny_one_tag
#print axioms no_two_top_same_leaf
end MatchingCount.DenseLeaf

