import MatchFullWinner
namespace MatchingCount.FullPair
open RankTwo RankTwo.AnnZero DemoteGeometry
open MemoTree hiding Tree
def countD {A : Type*} [DecidableEq A] (x : A) (xs : List A) : Nat := @List.count A instBEqOfDecidableEq x xs

def betweenPairs {m : Nat} (i j : Fin m) (c : Constraint m) : Prop :=
  (pairOf c.1=i ∧ pairOf c.2=j) ∨ (pairOf c.1=j ∧ pairOf c.2=i)

def incident {m : Nat} (x : Key m) (c : Constraint m) : Prop := c.1=x ∨ c.2=x

theorem norm_between {m : Nat} {i j : Fin m} (hij:i≠j) (c:Constraint m)
    (h:betweenPairs i j c) :
    normalize encodeCross c = some (min i j,max i j) := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · by_cases hh : i < j
    · simp [MemoTree.normalize,encodeCross,ha,hb,hij,hh,min_eq_left (le_of_lt hh),max_eq_right (le_of_lt hh)]
    · have hle : j ≤ i := le_of_not_gt hh
      simp [MemoTree.normalize,encodeCross,ha,hb,hij,hh,min_eq_right hle,max_eq_left hle]
  · by_cases hh : j < i
    · simp [MemoTree.normalize,encodeCross,ha,hb,Ne.symm hij,hh,min_eq_right (le_of_lt hh),max_eq_left (le_of_lt hh)]
    · have hle : i ≤ j := le_of_not_gt hh
      simp [MemoTree.normalize,encodeCross,ha,hb,Ne.symm hij,hh,min_eq_left hle,max_eq_right hle]

theorem internal_norm {m : Nat} {j : Fin m} {c:Constraint m} (h:internalAt j c) :
    normalize encodeCross c = none := by
  simp [MemoTree.normalize,encodeCross,h.1,h.2.1]

theorem left_right_ne {m : Nat} (i:Fin m) : (left i : Key m) ≠ right i := by
  intro h
  have hv:=congrArg Fin.val h
  change 2*i.val=2*i.val+1 at hv
  omega

theorem choose_unqueried {m : Nat} (i j : Fin m) (hij:i≠j) (T:List (Constraint m))
    (hcount:countD (some (min i j,max i j)) (T.map (normalize encodeCross)) < 2) :
    ∃ x:Key m, pairOf x=i ∧ ∀ c∈T, betweenPairs i j c → ¬ incident x c := by
  by_cases hl : ∃ c∈T, betweenPairs i j c ∧ incident (left i) c
  · refine ⟨right i,pairOf_right _,?_⟩
    intro d hd hdp hdi
    obtain ⟨c,hc,hcp,hci⟩:=hl
    have hne:c≠d:=by
      intro H
      subst d
      rcases hci with h1|h1 <;> rcases hdi with h2|h2
      · exact left_right_ne i (h1.symm.trans h2)
      · rcases hcp with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact hij (by rw [h2,pairOf_right] at hb; exact hb)
        · exact hij (by rw [h1,pairOf_left] at ha; exact ha)
      · rcases hcp with ⟨ha,hb⟩|⟨ha,hb⟩
        · exact hij (by rw [h1,pairOf_left] at hb; exact hb)
        · exact hij (by rw [h2,pairOf_right] at ha; exact ha)
      · exact left_right_ne i (h1.symm.trans h2)
    have H:=count_map_two (normalize encodeCross) T hc hd hne
      ((norm_between hij c hcp).trans (norm_between hij d hdp).symm)
    rw [norm_between hij c hcp] at H
    unfold countD at hcount
    exact (Nat.not_lt_of_ge H) hcount
  · refine ⟨left i,pairOf_left _,?_⟩
    intro c hc hp hi
    exact hl ⟨c,hc,hp,hi⟩

theorem penultimate_demote {m r : Nat} (hr : 2≤r) (hm : r≤m)
    (q : Fin m→Fin m) (hq : Function.Injective q) (t : MatchingCount.Tree m)
    (hc : Correct (fullTarget (by omega : 0<r) hm) (some r) [] t)
    (i j : Fin m) (hi:(q i).val=r-2) (hj:(q j).val=r-1)
    (hni : ∀ c∈trace (blockOrder q (fun _=>false)) t, ¬ internalAt i c)
    (x : Key m) (hx:pairOf x=i)
    (hxc : ∀ c∈trace (blockOrder q (fun _=>false)) t, betweenPairs i j c → ¬incident x c) : False := by
  let p:=blockOrder q (fun _=>false)
  let k:=fullTarget (by omega : 0<r) hm
  let e : Key m ≃ Key m := Equiv.ofBijective p ⟨block_inj q hq _,Finite.surjective_of_injective (block_inj q hq _)⟩
  have hxr : (p x).val < k.val := by
    change 2*(q (pairOf x)).val+x.val%2 < 2*r-1
    rw [hx,hi]
    omega
  let e' := demoteOrder e x k (Nat.le_of_lt hxr)
  let p' : Order m := e'
  have hpre : ∀ y, p' y ≤ k ↔ p y ≤ k := by
    intro y
    change (e' y).val ≤ k.val ↔ (e y).val ≤ k.val
    have h:=congrArg (fun S:Set (Key m)=> y∈S) (demoteOrder_prefix e x k (Nat.le_of_lt hxr))
    exact (by simpa [Nat.lt_succ_iff] using h)
  have hp' : Legal k (some r) p' := by
    refine ⟨e'.injective,?_⟩
    change (Finset.univ.filter fun a:Fin m=>p' (left a)≤k ∧ p' (right a)≤k).card=r
    simp only [hpre]
    exact (block_legal (by omega :0<r) hm q hq _).2
  have hseg : ∀ y:Key m, (p x).val < (p y).val → (p y).val≤k.val →
      pairOf y=i ∨ pairOf y=j := by
    intro y h1 h2
    change 2*(q (pairOf x)).val+x.val%2 < 2*(q (pairOf y)).val+y.val%2 at h1
    change 2*(q (pairOf y)).val+y.val%2≤2*r-1 at h2
    rw [hx,hi] at h1
    have hrank : (q (pairOf y)).val=r-2 ∨ (q (pairOf y)).val=r-1 := by omega
    rcases hrank with h|h
    · exact Or.inl (hq (Fin.ext (h.trans hi.symm)))
    · exact Or.inr (hq (Fin.ext (h.trans hj.symm)))
  have hs : ∀ c∈trace p t,
      (c.1=x → ¬ ((p x).val<(p c.2).val ∧ (p c.2).val≤k.val)) ∧
      (c.2=x → ¬ ((p x).val<(p c.1).val ∧ (p c.1).val≤k.val)) := by
    intro c hmem
    constructor
    · intro he H
      rcases hseg c.2 H.1 H.2 with h|h
      · apply hni c hmem
        refine ⟨he ▸ hx,h,?_⟩
        intro hEq
        rw [←hEq,he] at H
        omega
      · exact hxc c hmem (Or.inl ⟨he ▸ hx,h⟩) (Or.inl he)
    · intro he H
      rcases hseg c.1 H.1 H.2 with h|h
      · apply hni c hmem
        refine ⟨h,he ▸ hx,?_⟩
        intro hEq
        rw [hEq,he] at H
        omega
      · exact hxc c hmem (Or.inr ⟨h,he ▸ hx⟩) (Or.inr he)
  have hag : eval p' t=eval p t := by
    apply trace_agreement
    intro c hc'
    exact (demoteOrder_trace e x k (Nat.le_of_lt hxr) (trace p t) hs c hc').symm
  have old:=hc p (block_legal (by omega :0<r) hm q hq _) (by simp [Respects])
  have new:=hc p' hp' (by simp [Respects])
  rw [hag] at new
  have H := demoteOrder_changes_target e x k hxr
  apply H
  apply e'.injective
  rw [e'.apply_symm_apply]
  have hsame : e.symm k=eval p t := e.injective (by rw [e.apply_symm_apply];exact old.symm)
  rw [hsame]
  exact new.symm

#print axioms penultimate_demote
end MatchingCount.FullPair

