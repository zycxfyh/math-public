import MatchGeneralCharge
import MatchDemoteGeometry
import MatchFullStrong
namespace MatchingCount.GeneralLower
open RankTwo RankTwo.AnnZero.ExactCandidate FullPair DemoteGeometry
open GeneralCharge

def charged {m : Nat} (p : Order m) (k : Key m) (c:Constraint m) : Option (Key m) :=
  charge (fun x=>(p x).val) (k.val+1) c

theorem earlier_charged {m : Nat} (p : Order m) (k : Key m) (ann : Option Nat)
    (hp : Legal k ann p) (t : Tree m) (hc : Correct k ann [] t)
    (x : Key m) (hx : p x < k) :
    some x ∈ (trace p t).map (charged p k) := by
  let e : Key m ≃ Key m := Equiv.ofBijective p ⟨hp.1,Finite.surjective_of_injective hp.1⟩
  let e' := demoteOrder e x k (Nat.le_of_lt hx)
  let p' : Order m := e'
  have hpre : ∀ y, p' y ≤ k ↔ p y ≤ k := by
    intro y
    change (e' y).val ≤ k.val ↔ (e y).val ≤ k.val
    have H:=congrArg (fun S:Set (Key m)=> y∈S) (demoteOrder_prefix e x k (Nat.le_of_lt hx))
    simpa [Nat.lt_succ_iff] using H
  have hp' : Legal k ann p' := by
    refine ⟨e'.injective,?_⟩
    cases ann with
    | none => trivial
    | some r =>
      change pairCount p' k=r
      unfold pairCount
      simp only [hpre]
      exact hp.2
  by_contra hn
  have hs : ∀ c∈trace p t,
      (c.1=x → ¬ ((p x).val<(p c.2).val ∧ (p c.2).val≤k.val)) ∧
      (c.2=x → ¬ ((p x).val<(p c.1).val ∧ (p c.1).val≤k.val)) := by
    intro c hmem
    constructor
    · intro he H
      apply hn
      refine List.mem_map.mpr ⟨c,hmem,?_⟩
      have hh := (charge_top (rank:=fun y=>(p y).val) (k:=k.val+1) H.1 (by omega)).1
      rcases c with ⟨a,b⟩
      change a=x at he
      subst a
      exact hh
    · intro he H
      apply hn
      refine List.mem_map.mpr ⟨c,hmem,?_⟩
      have hh := (charge_top (rank:=fun y=>(p y).val) (k:=k.val+1) H.1 (by omega)).2
      rcases c with ⟨a,b⟩
      change b=x at he
      subst b
      exact hh
  have hag : eval p' t=eval p t := by
    apply trace_agreement
    intro c hmem
    exact (demoteOrder_trace e x k (Nat.le_of_lt hx) (trace p t) hs c hmem).symm
  have old:=hc p hp (by simp [Respects])
  have new:=hc p' hp' (by simp [Respects])
  rw [hag] at new
  have H:=demoteOrder_changes_target e x k hx
  apply H
  apply e'.injective
  rw [e'.apply_symm_apply]
  have hsame:e.symm k=eval p t:=e.injective (by rw [e.apply_symm_apply]; exact old.symm)
  rw [hsame]
  exact new.symm

theorem outside_charged {m : Nat} (p : Order m) (k : Key m) (ann : Option Nat)
    (hp : Legal k ann p) (t : Tree m) (hc : Correct k ann [] t)
    (x : Key m) (hx : k<p x)
    (hp' : Legal k ann (promote p x k.val (Nat.le_of_lt hx))) :
    some x ∈ (trace p t).map (charged p k) := by
  let p':=promote p x k.val (Nat.le_of_lt hx)
  have hxv : k.val < (p x).val := hx
  by_contra hn
  have hag : eval p' t=eval p t := by
    apply trace_agreement
    intro c hmem
    by_cases hab : p c.1<p c.2
    · have hnew : p' c.1<p' c.2 := by
        by_contra hb
        have hf := promote_flip p hp.1 x k.val (Nat.le_of_lt hx) c.1 c.2 hab hb
        apply hn
        refine List.mem_map.mpr ⟨c,hmem,?_⟩
        have hh := (charge_outside (rank:=fun y=>(p y).val) (k:=k.val+1)
          (show (p c.1).val<(p c.2).val from hab) (by rw [hf.1];omega)).1
        exact hh.trans (congrArg some hf.1)
      simp [hab,hnew]
    · by_cases hEq : c.1=c.2
      · simp [hEq]
      · have hba:p c.2<p c.1:=lt_of_le_of_ne (le_of_not_gt hab) (fun H=>hEq (hp.1 H.symm))
        have hnew:p' c.2<p' c.1:=by
          by_contra hb
          have hf:=promote_flip p hp.1 x k.val (Nat.le_of_lt hx) c.2 c.1 hba hb
          apply hn
          refine List.mem_map.mpr ⟨c,hmem,?_⟩
          have hh := (charge_outside (rank:=fun y=>(p y).val) (k:=k.val+1)
            (show (p c.2).val<(p c.1).val from hba) (by rw [hf.1];omega)).2
          exact hh.trans (congrArg some hf.1)
        exact ⟨fun H=>False.elim (hab H),fun H=>False.elim ((not_lt_of_ge (le_of_lt hnew)) H)⟩
  have old:=hc p hp (by simp [Respects])
  have new:=hc p' hp' (by simp [Respects])
  rw [hag] at new
  have hpos : p' x=k := Fin.ext (promote_pos p x k.val (Nat.le_of_lt hx))
  have hh:=hp'.1 (hpos.trans new.symm)
  rw [hh,old] at hx
  exact (lt_irrefl _) hx

theorem charge_original_bound {m : Nat} (p : Order m) (k : Key m) (ann : Option Nat)
    (hp:Legal k ann p) (t:Tree m) (hc:Correct k ann [] t) (O:Finset (Key m))
    (hO : ∀ x∈O, k<p x)
    (hlegal : ∀ x (h:x∈O), Legal k ann (promote p x k.val (Nat.le_of_lt (hO x h)))) :
    k.val+O.card ≤ actualCost p t := by
  let B:=FullPair.beforeSet (fun x=>(p x).val) (eval p t)
  have he:=hc p hp (by simp [Respects])
  have hcB:B.card=k.val:=by
    rw [FullPair.before_card p hp.1,he]
  have hd:Disjoint B O:=by
    apply Finset.disjoint_left.mpr
    intro x hx hxo
    have hlt: p x<p (eval p t):=(Finset.mem_filter.mp hx).2
    rw [he] at hlt
    exact (not_lt_of_ge (le_of_lt (hO x hxo))) hlt
  have H:=charge_budget (fun x=>(p x).val) (k.val+1) (trace p t) B O hd
    (by
      intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · apply earlier_charged p k ann hp t hc x
        have hh:p x<p (eval p t):=(Finset.mem_filter.mp h).2
        simpa [he] using hh
      · exact outside_charged p k ann hp t hc x (hO x h) (hlegal x h))
  rw [hcB,trace_length] at H
  exact H
#print axioms charge_original_bound
end MatchingCount.GeneralLower

