import MatchWeightProgress
namespace MatchingCount.WeightedLower
open DenseLeaf

theorem gain_join (W V f C : Nat) (h:9*W≤16*V) (H:V*9^f≤2^C*8^f) :
    W*9^(f+1)≤2^(C+1)*8^(f+1) := by
  calc
    _ = (9*W)*9^f := by rw [pow_succ];ring
    _ ≤ (16*V)*9^f := Nat.mul_le_mul_right _ h
    _ = 16*(V*9^f) := by ring
    _ ≤ 16*(2^C*8^f) := Nat.mul_le_mul_left _ H
    _ = _ := by rw [pow_succ,pow_succ];ring

theorem plain_join (W V f C : Nat) (h:W≤2*V) (H:V*9^f≤2^C*8^f) :
    W*9^f≤2^(C+1)*8^f := by
  calc
    _ ≤ (2*V)*9^f := Nat.mul_le_mul_right _ h
    _ = 2*(V*9^f) := by ring
    _ ≤ 2*(2^C*8^f) := Nat.mul_le_mul_left _ H
    _ = _ := by rw [pow_succ];ring

theorem adversary_path {m : Nat} (hm:32≤m) (cs : State m) (t : Tree m)
    (hc : Correct (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) cs t)
    (hpos:0<potential (medianKey (m:=m) (by omega :3≤m)) ((m+1)/4) cs) :
    ∃ p : Order m, Legal (medianKey (m:=m) (by omega :3≤m)) (some ((m+1)/4)) p ∧
      Respects p cs ∧ ∃ f : Nat, m/8≤progress cs+2*f ∧
      potential (medianKey (m:=m) (by omega :3≤m)) ((m+1)/4) cs*9^f≤
        2^(actualCost p t)*8^f := by
  let k:=medianKey (m:=m) (by omega :3≤m)
  let r:=(m+1)/4
  change Correct k (some r) cs t at hc
  change 0<potential k r cs at hpos
  change ∃ p:Order m,Legal k (some r) p ∧ Respects p cs ∧ ∃ f:Nat,
    m/8≤progress cs+2*f ∧ potential k r cs*9^f≤2^(actualCost p t)*8^f
  induction t generalizing cs with
  | leaf w =>
    have hf:=potential_pos_feasible k r cs hpos
    have H1:=leaf_potential_one k r cs w hc hf
    have H2:=progress_leaf hm r cs w hc hf
    obtain ⟨B,p,hp,hs⟩:=hf
    exact ⟨p,hp.1,hs,0,by simp [H2],by simp [H1,actualCost]⟩
  | ask a b y n iy inn =>
    by_cases he:a=b
    · subst b
      obtain ⟨p,hp,hs,f,hf,hW⟩:=inn cs (child_self k r cs a y n hc) hpos
      refine ⟨p,hp,hs,f,hf,?_⟩
      have H : potential k r cs ≤2*potential k r cs := by omega
      simpa [actualCost] using plain_join _ _ _ _ H hW
    · by_cases hfresh : (touched cs).card<m/8 ∧ (pairOf a∉touched cs ∨ pairOf b∉touched cs)
      · rcases choose_fresh hm cs a b he hfresh.2 hfresh.1 with H|H
        · change 9*potential k r cs≤16*potential k r ((a,b)::cs) at H
          have Hpos:0<potential k r ((a,b)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=iy ((a,b)::cs) (child_yes k r cs a b y n hc) Hpos
          have Hstep:=progress_step cs a b he
          have Hdir:=hs (a,b) (by simp)
          refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),f+1,by omega,?_⟩
          simpa [actualCost,Hdir] using gain_join _ _ _ _ H hW
        · change 9*potential k r cs≤16*potential k r ((b,a)::cs) at H
          have Hpos:0<potential k r ((b,a)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=inn ((b,a)::cs) (child_no k r cs a b y n hc) Hpos
          have Hstep:=progress_step cs b a (Ne.symm he)
          have Hdir:=hs (b,a) (by simp)
          refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),f+1,by omega,?_⟩
          simpa [actualCost,not_lt_of_ge (le_of_lt Hdir)] using gain_join _ _ _ _ H hW
      · have hsame : (m/8≤(touched cs).card)∨(pairOf a∈touched cs ∧ pairOf b∈touched cs):=by
          push_neg at hfresh
          by_cases H:(touched cs).card<m/8
          · exact Or.inr (hfresh H)
          · exact Or.inl (by omega)
        rcases choose_generic k r cs a b he with H|H
        · have Hpos:0<potential k r ((a,b)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=iy ((a,b)::cs) (child_yes k r cs a b y n hc) Hpos
          have Hstep:=progress_same cs a b he hsame
          have Hdir:=hs (a,b) (by simp)
          refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),f,by omega,?_⟩
          simpa [actualCost,Hdir] using plain_join _ _ _ _ H hW
        · have Hpos:0<potential k r ((b,a)::cs):=by omega
          obtain ⟨p,hp,hs,f,hf,hW⟩:=inn ((b,a)::cs) (child_no k r cs a b y n hc) Hpos
          have hsame':(m/8≤(touched cs).card)∨(pairOf b∈touched cs∧pairOf a∈touched cs):=by tauto
          have Hstep:=progress_same cs b a (Ne.symm he) hsame'
          have Hdir:=hs (b,a) (by simp)
          refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),f,by omega,?_⟩
          simpa [actualCost,not_lt_of_ge (le_of_lt Hdir)] using plain_join _ _ _ _ H hW

#print axioms adversary_path
end MatchingCount.WeightedLower

