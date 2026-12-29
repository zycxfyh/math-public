import MatchLeafPrune
namespace MatchingCount.DenseLeaf
open RankTwo RankTwo.AnnZero.ExactCandidate FullPair DemoteGeometry GeneralCharge GeneralLower

theorem earlier_family_charged {m : Nat} (p : Order m) (k : Key m) (ann : Option Nat)
    (B : Finset (Key m)) (hp : Legal k ann p) (hb : top p k=B) (t : Tree m)
    (hc : ∀ q, Legal k ann q → top q k=B → q (eval q t)=k)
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
  have hb' : top p' k=B := by
    rw [← hb]
    ext y
    simp only [top,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hpre y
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
  have old:=hc p hp hb
  have new:=hc p' hp' hb'
  rw [hag] at new
  have H:=demoteOrder_changes_target e x k hx
  apply H
  apply e'.injective
  rw [e'.apply_symm_apply]
  have hsame:e.symm k=eval p t:=e.injective (by rw [e.apply_symm_apply]; exact old.symm)
  rw [hsame]
  exact new.symm


def family {m : Nat} (k : Key m) (ann : Option Nat) (B : Finset (Key m))
    (p : Order m) : Prop := Legal k ann p ∧ top p k=B

theorem family_depth {m : Nat} (k : Key m) (ann : Option Nat) (B : Finset (Key m))
    (t : Tree m) (hc : Correct k ann [] t) (p : Order m) (hp : family k ann B p) :
    k.val ≤ actualCost p (trim (family k ann B) t) := by
  let u := trim (family k ann B) t
  have hu : ∀ q, Legal k ann q → top q k=B → q (eval q u)=k := by
    intro q hq hB
    have he:=trim_eval (family k ann B) t q ⟨hq,hB⟩
    change eval q u=eval q t at he
    rw [he]
    exact hc q hq (by simp [Respects])
  let T:=FullPair.beforeSet (fun x=>(p x).val) (eval p u)
  have hT : T.card=k.val := by
    rw [FullPair.before_card p hp.1.1,hu p hp.1 hp.2]
  have H:=charge_budget (fun x=>(p x).val) (k.val+1) (trace p u) T ∅
    (by simp)
    (by
      intro x hx
      have hxT : x∈T := by simpa using hx
      have ht : p x<p (eval p u):=(Finset.mem_filter.mp hxT).2
      rw [hu p hp.1 hp.2] at ht
      exact earlier_family_charged p k ann B hp.1 hp.2 u hu x ht)
  rw [hT,trace_length] at H
  simpa [u] using H

theorem family_count_lower {m : Nat} (k : Key m) (ann : Option Nat)
    (I : Finset (Finset (Key m))) (hI : ∀ B∈I, ∃ p, family k ann B p)
    (t : Tree m) (hc : Correct k ann [] t) :
    I.card * 2^k.val ≤ liveLeaves (Legal k ann) t := by
  classical
  have h1 : ∀ B∈I, 2^k.val ≤ liveLeaves (family k ann B) t := by
    intro B hB
    exact live_lower (family k ann B) t (hI B hB) k.val
      (family_depth k ann B t hc)
  have h2 := Finset.sum_le_sum h1
  simp only [Finset.sum_const,nsmul_eq_mul] at h2
  have h3:=family_live_bound I (family k ann) (Legal k ann) t
    (fun i hi p hp=>hp.1)
    (by
      intro i hi j hj p q hp hq he
      rw [← hp.2,← hq.2]
      exact same_address_top k ann t hc p q hp.1 hq.1 he)
  exact h2.trans h3

theorem family_cost_lower {m : Nat} (k : Key m) (ann : Option Nat)
    (I : Finset (Finset (Key m))) (hI : ∀ B∈I, ∃ p, family k ann B p)
    (t : Tree m) (hc : Correct k ann [] t) (C : Nat)
    (hb : ∀ p, Legal k ann p → actualCost p t≤C) :
    I.card * 2^k.val ≤ 2^C := by
  let u := truncate k C t
  have hu : Correct k ann [] u := by
    intro p hp hs
    have he := truncate_correct_path k p C t (hb p hp)
    change eval p u = eval p t at he
    rw [he]
    exact hc p hp hs
  have H:=family_count_lower k ann I hI u hu
  have H2:=live_upper (Legal k ann) u
  have H3:2^(height u)≤2^C := Nat.pow_le_pow_right (by omega) (truncate_height k C t)
  exact H.trans (H2.trans H3)

#print axioms family_depth
#print axioms family_count_lower
#print axioms family_cost_lower
end MatchingCount.DenseLeaf

