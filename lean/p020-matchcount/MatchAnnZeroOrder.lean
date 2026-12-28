import MatchRankTwoOrdered
namespace MatchingCount
namespace RankTwo
namespace AnnZero

def key0 {m : Nat} (hm : 2≤m) : Key m := ⟨0,by omega⟩
def key1 {m : Nat} (hm : 2≤m) : Key m := ⟨1,by omega⟩
def key2 {m : Nat} (hm : 2≤m) : Key m := ⟨2,by omega⟩
def baselineVal (v : Nat) : Nat := if v=1 then 2 else if v=2 then 1 else v
def baseline {m : Nat} (hm : 2≤m) (x : Key m) : Key m :=
  ⟨baselineVal x.val,by have hx:=x.isLt; unfold baselineVal; split_ifs <;> omega⟩

theorem baseline_inj {m : Nat} (hm : 2≤m) : Function.Injective (baseline hm) := by
  intro a b h
  apply Fin.ext
  have he := congrArg Fin.val h
  change baselineVal a.val = baselineVal b.val at he
  unfold baselineVal at he
  split_ifs at he <;> omega

theorem zero_count {m : Nat} (hm : 0<m) (p : Order m) (hi : Function.Injective p)
    (a b : Key m) (ha : (p a).val=0) (hb : (p b).val=1) (hne : pairOf a ≠ pairOf b) :
    Legal (target hm) (some 0) p := by
  refine ⟨hi,?_⟩
  have hs : (Finset.univ.filter fun j : Fin m => p (left j) ≤ target hm ∧ p (right j) ≤ target hm) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    have ha' : p a ≤ target hm := by change (p a).val≤1; omega
    have hb' : p b ≤ target hm := by change (p b).val≤1; omega
    have pa : pairOf a=j := by
      rcases small_key_in_pair hm p hi j hh.1 hh.2 a ha' with he|he
      · rw [he,pairOf_left]
      · rw [he,pairOf_right]
    have pb : pairOf b=j := by
      rcases small_key_in_pair hm p hi j hh.1 hh.2 b hb' with he|he
      · rw [he,pairOf_left]
      · rw [he,pairOf_right]
    exact hne (pa.trans pb.symm)
  simp [pairCount,hs]

theorem baseline_legal_zero {m : Nat} (hm : 2≤m) : Legal (target (by omega : 0<m)) (some 0) (baseline hm) := by
  apply zero_count _ _ (baseline_inj hm) (key0 hm) (key2 hm)
  · rfl
  · rfl
  · intro h
    have hv := congrArg Fin.val h
    simp [pairOf,key0,key2] at hv

def insertSecondVal (v j : Nat) : Nat := if j=v then 1 else if 1≤j ∧ j<v then j+1 else j

def insertSecond {m : Nat} (hm : 2≤m) (x : Key m) (hx : 3≤x.val) (y : Key m) : Key m :=
    ⟨insertSecondVal x.val (baselineVal y.val),by
      have hy:=y.isLt
      have hxx:=x.isLt
      unfold insertSecondVal baselineVal
      split_ifs <;> omega⟩

theorem insert_inj {m : Nat} (hm : 2≤m) (x : Key m) (hx : 3≤x.val) : Function.Injective (insertSecond hm x hx) := by
  intro a b h
  have hh := congrArg Fin.val h
  change insertSecondVal x.val (baselineVal a.val) = insertSecondVal x.val (baselineVal b.val) at hh
  have he : baselineVal a.val = baselineVal b.val := by
    unfold insertSecondVal at hh
    split_ifs at hh <;> omega
  apply baseline_inj hm
  exact Fin.ext he

theorem insert_legal {m : Nat} (hm : 2≤m) (x : Key m) (hx : 3≤x.val) :
    Legal (target (by omega : 0<m)) (some 0) (insertSecond hm x hx) := by
  apply zero_count _ _ (insert_inj hm x hx) (key0 hm) x
  · change insertSecondVal x.val (baselineVal 0)=0
    unfold insertSecondVal baselineVal; split_ifs <;> omega
  · change insertSecondVal x.val (baselineVal x.val)=1
    unfold insertSecondVal baselineVal; split_ifs <;> omega
  · intro h
    have he := congrArg Fin.val h
    simp [pairOf,key0] at he
    omega

theorem insert_changes_answer {m : Nat} (hm : 2≤m) (x : Key m) (hx : 3≤x.val) :
    insertSecond hm x hx (key2 hm) ≠ target (by omega : 0<m) := by
  intro h
  have he := congrArg Fin.val h
  change insertSecondVal x.val 1=1 at he
  unfold insertSecondVal at he; split_ifs at he <;> omega

theorem insert_flip {m : Nat} (hm : 2≤m) (x : Key m) (hx : 3≤x.val) (a b : Key m)
    (hab : baseline hm a < baseline hm b)
    (hf : ¬ insertSecond hm x hx a < insertSecond hm x hx b) : b=x := by
  change baselineVal a.val < baselineVal b.val at hab
  change ¬insertSecondVal x.val (baselineVal a.val) < insertSecondVal x.val (baselineVal b.val) at hf
  have hb : baselineVal b.val=x.val := by unfold insertSecondVal at hf; split_ifs at hf <;> omega
  apply Fin.ext
  unfold baselineVal at hb
  split_ifs at hb <;> omega

def switched {m : Nat} (hm : 2≤m) : Order m := swapFirst (by omega) ∘ baseline hm

theorem switched_legal {m : Nat} (hm : 2≤m) : Legal (target (by omega : 0<m)) (some 0) (switched hm) := by
  apply zero_count _ _ ((swap_injective (by omega)).comp (baseline_inj hm)) (key2 hm) (key0 hm)
  · rfl
  · rfl
  · intro h
    have hv := congrArg Fin.val h
    simp [pairOf,key0,key2] at hv

theorem switched_changes_answer {m : Nat} (hm : 2≤m) : switched hm (key2 hm) ≠ target (by omega : 0<m) := by
  intro h
  have hv:=congrArg Fin.val h
  change 0=1 at hv
  omega

theorem switched_flip {m : Nat} (hm : 2≤m) (a b : Key m)
    (hab : baseline hm a < baseline hm b) (hf : ¬ switched hm a < switched hm b) : b=key2 hm := by
  change baselineVal a.val < baselineVal b.val at hab
  change ¬swapVal (baselineVal a.val)<swapVal (baselineVal b.val) at hf
  have hb : baselineVal b.val=1 := by unfold swapVal at hf; split_ifs at hf <;> omega
  apply baseline_inj hm
  exact Fin.ext hb
end AnnZero
end RankTwo
end MatchingCount
