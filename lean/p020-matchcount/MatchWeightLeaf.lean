import MatchWeightGain
namespace MatchingCount.WeightedLower
open DenseLeaf DemoteGeometry

theorem leaf_upward {m : Nat} (k : Key m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct k (some r) cs (.leaf w)) (p : Order m)
    (hp : Legal k (some r) p) (hs : Respects p cs) (x : Key m) (hx:p x<k) :
    ∃ y, (x,y)∈cs ∧ p y≤k := by
  by_contra hn
  let e : Key m ≃ Key m := Equiv.ofBijective p ⟨hp.1,Finite.surjective_of_injective hp.1⟩
  let e' := demoteOrder e x k (Nat.le_of_lt hx)
  let q : Order m := e'
  have hpre : ∀ y,q y≤k ↔ p y≤k := by
    intro y
    change (e' y).val≤k.val ↔ (e y).val≤k.val
    have H:=congrArg (fun S:Set (Key m)=> y∈S) (demoteOrder_prefix e x k (Nat.le_of_lt hx))
    simpa [Nat.lt_succ_iff] using H
  have hq:Legal k (some r) q:=by
    refine ⟨e'.injective,?_⟩
    change pairCount q k=r
    unfold pairCount
    simp only [hpre]
    exact hp.2
  have hsafe : ∀ c∈cs,
      (c.1=x → ¬ ((p x).val<(p c.2).val ∧ (p c.2).val≤k.val)) ∧
      (c.2=x → ¬ ((p x).val<(p c.1).val ∧ (p c.1).val≤k.val)) := by
    intro c hmem
    rcases c with ⟨a,b⟩
    constructor
    · intro H h'
      change a=x at H
      subst a
      exact hn ⟨b,hmem,h'.2⟩
    · intro H h'
      change b=x at H
      subst b
      exact (not_lt_of_ge (le_of_lt (hs (a,x) hmem))) h'.1
  have hqs : Respects q cs := by
    intro c hmem
    exact (demoteOrder_trace e x k (Nat.le_of_lt hx) cs hsafe c hmem).mpr (hs c hmem)
  have hqw:q w=k := hc q hq hqs
  have hqx:q x=k := demoteOrder_target e x k (Nat.le_of_lt hx)
  have heq:x=w:=e'.injective (hqx.trans hqw.symm)
  have hpw:p w=k:=hc p hp hs
  rw [heq,hpw] at hx
  exact (lt_irrefl _) hx

theorem leaf_connected {m : Nat} (k : Key m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct k (some r) cs (.leaf w)) (p : Order m)
    (hp : Legal k (some r) p) (hs : Respects p cs) :
    ∀ x∈top p k,reps (top p k) cs x=reps (top p k) cs w := by
  have hw:p w=k:=hc p hp hs
  have H : ∀ d : Nat, ∀ x : Key m, p x≤k → k.val-(p x).val=d →
      reps (top p k) cs x=reps (top p k) cs w := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hx hd
      by_cases he:p x=k
      · have E:x=w:=hp.1 (he.trans hw.symm)
        simp [E]
      have hlt:p x<k:=lt_of_le_of_ne hx he
      obtain ⟨y,hy,hyB⟩:=leaf_upward k r cs w hc p hp hs x hlt
      have hxy:p x<p y:=hs _ hy
      have hxyv:(p x).val<(p y).val:=hxy
      have hyv:(p y).val≤k.val:=hyB
      have hgap:k.val-(p y).val<d:=by omega
      have H1:=ih _ hgap y hyB rfl
      have H2:=reps_edges (top p k) cs (x,y) hy
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyB⟩)
      exact H2.trans H1
  intro x hx
  exact H _ x (Finset.mem_filter.mp hx).2 rfl

theorem leaf_same_top {m : Nat} (k : Key m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct k (some r) cs (.leaf w)) (p q : Order m)
    (hp : Legal k (some r) p) (hs : Respects p cs) (hq:Legal k (some r) q) (hqs:Respects q cs) :
    top p k=top q k := by
  have hw:p w=k:=hc p hp hs
  have hqw:q w=k:=hc q hq hqs
  have H : ∀ d : Nat, ∀ x : Key m, p x≤k → k.val-(p x).val=d → q x≤k := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x hx hd
      by_cases he:p x=k
      · have E:x=w:=hp.1 (he.trans hw.symm)
        simp [E,hqw]
      have hlt:p x<k:=lt_of_le_of_ne hx he
      obtain ⟨y,hy,hyB⟩:=leaf_upward k r cs w hc p hp hs x hlt
      have hxy:p x<p y:=hs _ hy
      have hxyv:(p x).val<(p y).val:=hxy
      have hyv:(p y).val≤k.val:=hyB
      have hg:k.val-(p y).val<d:=by omega
      exact (le_of_lt (hqs _ hy)).trans (ih _ hg y hyB rfl)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H _ x (Finset.mem_filter.mp hx).2 rfl⟩
  · rw [top_card p hp.1,top_card q hq.1]

theorem leaf_component_one {m : Nat} (k : Key m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct k (some r) cs (.leaf w))
    (B : Finset (Key m)) (hf:feasible k r B cs) : components B cs=1 := by
  obtain ⟨p,hp,hs⟩:=hf
  have hB:B=top p k:=hp.2.symm
  subst B
  have H : (top p k).image (reps (top p k) cs)={reps (top p k) cs w}:=by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_singleton.mpr (leaf_connected k r cs w hc p hp.1 hs x hx)
    · intro h
      rw [Finset.mem_singleton.mp h]
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_eq (hc p hp.1 hs)⟩,rfl⟩
  simp [components,H]

theorem feasible_legalSet {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m)) (cs : State m)
    (hf:feasible k r B cs) : B∈legalSets k r := by
  obtain ⟨p,hp,hs⟩:=hf
  have hcard:B.card=k.val+1:=by rw [← hp.2,top_card p hp.1.1]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,?_⟩
  rw [← hp.2,← pairCount_top]
  exact hp.1.2

theorem potential_pos_feasible {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (h:0<potential k r cs) : ∃ B, feasible k r B cs := by
  classical
  by_contra hn
  push_neg at hn
  have Hz : potential k r cs=0:=by
    unfold potential
    apply Finset.sum_eq_zero
    intro B hB
    simp [value,hn B]
  omega

theorem leaf_potential_one {m : Nat} (k : Key m) (r : Nat) (cs : State m) (w : Key m)
    (hc : Correct k (some r) cs (.leaf w))
    (hf:∃ B,feasible k r B cs) : potential k r cs=1 := by
  classical
  obtain ⟨B,hB⟩:=hf
  have hm:B∈legalSets k r:=feasible_legalSet k r B cs hB
  have hUniq : ∀ A, feasible k r A cs → A=B := by
    intro A hA
    obtain ⟨p,hp,hs⟩:=hA
    obtain ⟨q,hq,hqs⟩:=hB
    rw [← hp.2,← hq.2]
    exact leaf_same_top k r cs w hc p q hp.1 hs hq.1 hqs
  unfold potential
  rw [Finset.sum_eq_single B]
  · simp [value,hB,weight,leaf_component_one k r cs w hc B hB]
  · intro A hA hne
    have hn:¬feasible k r A cs:=fun h=>hne (hUniq A h)
    simp [value,hn]
  · exact fun h=>False.elim (h hm)

#print axioms leaf_connected
#print axioms leaf_same_top
#print axioms leaf_potential_one
end MatchingCount.WeightedLower

