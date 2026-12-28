import MatchFullPenultimate
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero
open MemoTree hiding Tree

theorem countD_pos {A : Type*} [DecidableEq A] (x:A) (xs:List A) (h:x∈xs) :
    1≤countD x xs := by
  unfold countD
  exact List.count_pos_iff.mpr h

theorem countD_eq {A : Type*} [DecidableEq A] [BEq A] [LawfulBEq A] (x:A) (xs:List A) :
    countD x xs = xs.count x := by
  unfold countD
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a=x
    · subst a
      simp only [List.count_cons, beq_self_eq_true, ite_true, ih]
    · have hh : x≠a := Ne.symm h
      simp [List.count_cons,h,hh,ih]
theorem full_pair_two_discard {m r : Nat} (hr : 2≤r) (hm : r≤m)
    (q : Fin m→Fin m) (hq : Function.Injective q) (t : MatchingCount.Tree m)
    (hc : Correct (fullTarget (by omega : 0<r) hm) (some r) [] t) :
    repCost q (memoCompress t)+2 ≤ actualCost (blockOrder q (fun _=>false)) t := by
  let p:=blockOrder q (fun _=>false)
  let j:=pairOf (eval p t)
  let T:=trace p t
  let xs:=T.map (normalize encodeCross)
  have hout:=hc p (block_legal (by omega :0<r) hm q hq _) (by simp [Respects])
  have hv:=congrArg Fin.val hout
  change 2*(q j).val+(eval p t).val%2=2*r-1 at hv
  have hj:(q j).val=r-1:=by omega
  let i:= (Equiv.ofBijective q ⟨hq,Finite.surjective_of_injective hq⟩).symm
    ⟨r-2,by omega⟩
  have hi:(q i).val=r-2:=by
    change ((Equiv.ofBijective q ⟨hq,Finite.surjective_of_injective hq⟩)
      ((Equiv.ofBijective q ⟨hq,Finite.surjective_of_injective hq⟩).symm ⟨r-2,by omega⟩)).val=r-2
    rw [Equiv.apply_symm_apply]
  have hij:i≠j:=by
    intro H
    rw [H,hj] at hi
    omega
  obtain ⟨a,ha,hai⟩:=must_winner_internal (by omega :0<r) hm q hq t hc
  have ha0 : normalize encodeCross a = none := internal_norm hai
  have hm0 : none∈xs := List.mem_map.mpr ⟨a,ha,ha0⟩
  have hcost : repCost q (memoCompress t) = (DistinctCharge.keys xs).card :=
    (memoCompress_path q hq t).2
  have hlen : xs.length = actualCost p t := by
    simp [xs,T,trace_length]
  rw [hcost,← hlen]
  by_cases hI : ∃ b∈T, internalAt i b
  · obtain ⟨b,hb,hbi⟩:=hI
    have hab:a≠b:=by
      intro H
      subst b
      exact hij (hbi.1.symm.trans hai.1)
    have hb0 : normalize encodeCross b = none := internal_norm hbi
    have H:=count_map_two (normalize encodeCross) T ha hb hab (ha0.trans hb0.symm)
    rw [ha0] at H
    have HH : 2 ≤ countD none xs := H
    rw [countD_eq] at HH
    exact DistinctCharge.budget_two_internal xs HH
  · have hni : ∀ c∈T, ¬ internalAt i c := fun c hmem h=>hI ⟨c,hmem,h⟩
    by_cases hC : 2 ≤ countD (some (min i j,max i j)) xs
    · exact DistinctCharge.budget_internal_duplicate (min i j,max i j) xs
        (by simpa only [countD_eq] using countD_pos none xs hm0) (by simpa only [countD_eq] using hC)
    · obtain ⟨x,hx,hxc⟩:=choose_unqueried i j hij T (by omega : countD (some (min i j,max i j)) xs < 2)
      exact False.elim (penultimate_demote hr hm q hq t hc i j hi hj hni x hx hxc)

theorem full_pair_strong_sandwich {m r C : Nat} (hr : 2≤r) (hm : 2*r≤m)
    (hOpt : RepPathExact (by omega :0<r) (by omega :r≤m) C) :
    (∃ T : MatchingCount.Tree m, Correct (fullTarget (by omega :0<r) (by omega :r≤m)) (some r) [] T ∧
      ∀ p, Legal (fullTarget (by omega :0<r) (by omega :r≤m)) (some r) p → actualCost p T≤C+r) ∧
    ∀ T : MatchingCount.Tree m,
      (∀ p, Legal (fullTarget (by omega :0<r) (by omega :r≤m)) (some r) p → actualCost p T<C+2) →
      ¬Correct (fullTarget (by omega :0<r) (by omega :r≤m)) (some r) [] T := by
  obtain ⟨⟨t,hc,hcost⟩,hl⟩:=hOpt
  refine ⟨full_pair_selector_upper (by omega) (by omega) t hc C hcost,?_⟩
  intro T ht hc
  apply hl (memoCompress T) _ (memoCompress_correct (by omega :0<r) (by omega :r≤m) T hc)
  intro q hq
  have hbound:=full_pair_two_discard hr (by omega :r≤m) q hq T hc
  have horig:=ht (blockOrder q (fun _=>false)) (block_legal (by omega :0<r) (by omega:r≤m) q hq _)
  omega

#print axioms full_pair_two_discard
#print axioms full_pair_strong_sandwich
end MatchingCount.FullPair

