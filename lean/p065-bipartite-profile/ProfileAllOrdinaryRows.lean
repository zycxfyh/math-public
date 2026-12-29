import ProfileCostOnlyTail

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Actual indexed quota realizes the row, not just its numerical cost.
    The erased low entry is distinguished; all other non-full entries have
    the two consecutive values, with the specified number of upper entries. -/
def RealizesOrdinaryRow {k : ℕ} (m a : ℕ) (x : Fin k→ℕ) (z d e : ℕ) : Prop :=
  rowOK k m a z d e ∧ lowForm m x ∧
    ∃ j∈lowSet m x, x j=z ∧ (lowSet m x).card=k-a/m ∧
      (∀ i∈(lowSet m x).erase j, x i=d ∨ x i=d+1) ∧
      (((lowSet m x).erase j).filter (fun i => x i=d+1)).card=e

def ordinaryLowRowAtCost {k : ℕ} (p : ℝ) (m a : ℕ) (x : Fin k→ℕ) (c : ℝ) : Prop :=
  (a=k*m ∧ (∀ i, x i=m) ∧ c=0) ∨
    ∃ z d e : ℕ, RealizesOrdinaryRow m a x z d e ∧ c=rowCost p k m a z d e

/-- A single additive fold handles both mass and real cost. -/
private theorem ordinary_tail_fold {M : Type*} [AddCommMonoid M] {k : ℕ}
    (T : Finset (Fin k)) (x : Fin k→ℕ) (d : ℕ) (f : ℕ→M)
    (hv : ∀ i∈T, x i=d ∨ x i=d+1) :
    ∑ i∈T, f (x i) =
      (T.card-(T.filter (fun i => x i=d+1)).card) • f d +
        (T.filter (fun i => x i=d+1)).card • f (d+1) := by
  classical
  let E := T.filter (fun i => x i=d+1)
  let R := T.filter (fun i => x i≠d+1)
  have he (i : Fin k) (hi : i∈E) : x i=d+1 := (Finset.mem_filter.mp hi).2
  have hr (i : Fin k) (hi : i∈R) : x i=d :=
    (hv i (Finset.mem_filter.mp hi).1).resolve_right (Finset.mem_filter.mp hi).2
  have hc := Finset.card_filter_add_card_filter_not (s:=T) (p:=fun i=>x i=d+1)
  change E.card+R.card=T.card at hc
  have hR : R.card=T.card-E.card := by omega
  have hs := Finset.sum_filter_add_sum_filter_not T (fun i=>x i=d+1) (fun i=>f (x i))
  change (∑ i∈E,f (x i))+(∑ i∈R,f (x i))=∑ i∈T,f (x i) at hs
  rw [Finset.sum_congr rfl (fun i hi=>congrArg f (he i hi)),
      Finset.sum_congr rfl (fun i hi=>congrArg f (hr i hi))] at hs
  simp only [Finset.sum_const] at hs
  rw [hR,add_comm] at hs
  exact hs.symm

theorem realizesOrdinaryRow_cost {k m a z d e : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hp : 1≤p) (h : RealizesOrdinaryRow m a x z d e) :
    cost m p x=rowCost p k m a z d e := by
  obtain ⟨_,_,j,hj,hz,hcard,hvalues,he⟩ := h
  let T := (lowSet m x).erase j
  have ht : T.card=k-a/m-1 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hj,hcard]
  have htail := ordinary_tail_fold T x d (fun n=>F m p n) hvalues
  change (∑ i∈T,F m p (x i)) =
    (T.card-(T.filter (fun i=>x i=d+1)).card) • F m p d +
      (T.filter (fun i=>x i=d+1)).card • F m p (↑(d+1:ℕ)) at htail
  rw [show (T.filter (fun i=>x i=d+1)).card=e from he,ht] at htail
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at htail
  have hs := Finset.sum_erase_add (lowSet m x) (fun i=>F m p (x i)) hj
  change (∑ i∈T,F m p (x i))+F m p (x j)=∑ i∈lowSet m x,F m p (x i) at hs
  rw [htail,hz] at hs
  rw [low_cost hp,←hs]
  unfold rowCost
  ring

theorem ordinaryLowRowAtCost_value {k m a : ℕ} {p c : ℝ} {x : Fin k→ℕ}
    (hp : 1≤p) (h : ordinaryLowRowAtCost p m a x c) : cost m p x=c := by
  rcases h with ⟨_,hall,rfl⟩|⟨z,d,e,hrow,rfl⟩
  · unfold cost
    apply Finset.sum_eq_zero
    intro i _
    rw [hall i,full_cost m hp]
  · exact realizesOrdinaryRow_cost hp hrow

theorem ordinary_low_row_of_costOnly {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : costOnlyMinimal m a p x) (hl : lowForm m x) :
    ordinaryLowRowAtCost p m a x (cost m p x) := by
  classical
  let S := lowSet m x
  have hdiv : a/m=k-S.card := costOnly_full_count hm hp hx hl
  have hmass : a=(a/m)*m+∑ i∈S,x i := by
    rw [hdiv]
    exact low_mass hx.1
  have hres : (∑ i∈S,x i)<m := costOnly_residual_mass_lt hm hp hx hl
  by_cases hS : S.Nonempty
  · have hSc : S.card≤k := by simpa using Finset.card_le_univ S
    have hSpos := Finset.card_pos.mpr hS
    have hr : a/m<k := by omega
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S x hS
    let T := S.erase j
    let t := k-a/m-1
    have ht : T.card=t := by
      dsimp [T,t]
      rw [Finset.card_erase_of_mem hj]
      omega
    have hzlo : 2*x j≤m := (hl j).resolve_left (mem_lowSet.mp hj)
    obtain ⟨d,e,he,hd,hvalues,hup,hzero,hpos⟩ :
        ∃ d e : ℕ, e=(T.filter (fun i=>x i=d+1)).card ∧ 2*d≤m ∧
          (∀ i∈T, x i=d ∨ x i=d+1) ∧ (e>0→2*(d+1)≤m) ∧
          (t=0→d=0∧e=0) ∧ (t>0→e<t) := by
      by_cases hT : T.Nonempty
      · obtain ⟨l,hlT,hmin⟩ := Finset.exists_min_image T x hT
        let d := x l
        let E := T.filter (fun i=>x i=d+1)
        have hvals (i : Fin k) (hi : i∈T) : x i=d ∨ x i=d+1 := by
          have hmin' : d≤x i := hmin i hi
          have hmax' : x i≤d+1 := costOnly_low_tail_after_max hm hp hx hl hj hlT hi hmax
          omega
        have hd : 2*d≤m := (hl l).resolve_left (mem_lowSet.mp (Finset.mem_erase.mp hlT).2)
        have htpos : 0<t := by rw [←ht]; exact Finset.card_pos.mpr hT
        have hEsmall : E.card<t := by
          have hnot : l∉E := by simp [E,d]
          have hsub : E⊆T := Finset.filter_subset _ _
          have hss : E⊂T := Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub,fun heq=>hnot (heq.symm ▸ hlT)⟩
          exact (Finset.card_lt_card hss).trans_le ht.le
        refine ⟨d,E.card,rfl,hd,hvals,?_,?_,fun _=>hEsmall⟩
        · intro hn
          obtain ⟨i,hi⟩ := Finset.card_pos.mp hn
          have hv := (hl i).resolve_left
            (mem_lowSet.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).2)
          rw [show x i=d+1 from (Finset.mem_filter.mp hi).2] at hv
          exact hv
        · intro hz; omega
      · have hT0 : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hT
        have ht0 : t=0 := by rw [hT0] at ht; simpa using ht.symm
        refine ⟨0,0,by simp [hT0],by omega,?_,by omega,by simp,by omega⟩
        intro i hi; simp [hT0] at hi
    have hle : e≤t := by
      by_cases ht0 : t=0
      · have := (hzero ht0).2; omega
      · have := hpos (by omega); omega
    have hfold := ordinary_tail_fold T x d (fun n : ℕ=>n) hvalues
    rw [←he,ht] at hfold
    simp only [nsmul_eq_mul] at hfold
    have hmul : (t-e)*d+e*(d+1)=t*d+e := by
      rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul]
      have := Nat.mul_le_mul_right d hle
      omega
    change (∑ i∈T,x i)=(t-e)*d+e*(d+1) at hfold
    rw [hmul] at hfold
    have hs := Finset.sum_erase_add S x hj
    change (∑ i∈T,x i)+x j=∑ i∈S,x i at hs
    rw [hfold] at hs
    have hOK : rowOK k m a (x j) d e := by
      change a/m<k ∧ 2*x j≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
        (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧
        a=(a/m)*m+x j+t*d+e ∧ x j+t*d+e<m
      exact ⟨hr,hzlo,hd,hup,hzero,hpos,by omega,by omega⟩
    have hrow : RealizesOrdinaryRow m a x (x j) d e :=
      ⟨hOK,hl,j,hj,rfl,(show S.card=k-a/m by omega),hvalues,he.symm⟩
    exact Or.inr ⟨x j,d,e,hrow,realizesOrdinaryRow_cost hp hrow⟩
  · have hS0 : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hall (i : Fin k) : x i=m := by
      by_contra hne
      have hi : i∈S := mem_lowSet.mpr hne
      rw [hS0] at hi
      simp at hi
    have ha0 : a=(k-S.card)*m+∑ i∈S,x i := low_mass hx.1
    rw [hS0] at ha0
    have ha : a=k*m := by simpa using ha0
    have hcost : cost m p x=0 := by
      rw [low_cost hp]
      change ∑ i∈S,F m p (x i)=0
      simp [hS0]
    exact Or.inl ⟨ha,hall,hcost⟩

/-- All ordinary optima, in either orientation, consume rows attaining the
    already proved finite minimum. No new numerical minimum is defined. -/
theorem costOnly_all_rows_iff {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : feasible m a x) :
    costOnlyMinimal m a p x ↔ ∃ c, minimumValue p k m a=some c ∧
      (ordinaryLowRowAtCost p m a x c ∨
        ordinaryLowRowAtCost p m (k*m-a) (complement m x) c) := by
  constructor
  · intro h
    refine ⟨cost m p x,(costOnly_minimum_iff hm hp hx).mp h,?_⟩
    rcases costOnly_low_orientation hp h with hl|hl
    · exact Or.inl (ordinary_low_row_of_costOnly hm hp h hl)
    · have hr := ordinary_low_row_of_costOnly hm hp (costOnly_complement h) hl
      rw [cost_complement hx.1,Fintype.card_fin] at hr
      exact Or.inr hr
  · rintro ⟨c,hc,hr|hr⟩
    · apply (costOnly_minimum_iff hm hp hx).mpr
      rw [ordinaryLowRowAtCost_value hp hr]; exact hc
    · have hv := ordinaryLowRowAtCost_value hp hr
      rw [cost_complement hx.1] at hv
      exact (costOnly_minimum_iff hm hp hx).mpr (by rw [hv]; exact hc)

/-- Original complete bipartite graph, arbitrary actual balanced partition.
    The condition classifies its actual left counts, not just an optimizer
    produced by a realization algorithm. -/
theorem complete_all_minimizing_partitions {k m a : ℕ} {p : ℝ}
    (hm : 0<m) (hp : 1≤p) {q : Fin a ⊕ Fin (k*m-a)→Fin k} (hq : balanced m q) :
    (∀ v : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m v →
      graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q ≤
      graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) v) ↔
      ∃ c, minimumValue p k m a=some c ∧
        (ordinaryLowRowAtCost p m a (leftCount q) c ∨
          ordinaryLowRowAtCost p m (k*m-a) (complement m (leftCount q)) c) := by
  have hqf : feasible m a (leftCount q) := by simpa using (complete_quota q m hq).1
  rw [←costOnly_all_rows_iff hm hp hqf]
  constructor
  · intro h
    refine ⟨hqf,?_⟩
    intro x hx
    obtain ⟨v,hv,hvc,_⟩ := quota_balanced hx
    simpa only [complete_cost p q m hq,complete_cost p v m hv,hvc] using h v hv
  · intro h v hv
    rw [complete_cost p q m hq,complete_cost p v m hv]
    exact h.2 _ (by simpa using (complete_quota v m hv).1)

#print axioms realizesOrdinaryRow_cost
#print axioms ordinaryLowRowAtCost_value
#print axioms ordinary_low_row_of_costOnly
#print axioms costOnly_all_rows_iff
#print axioms complete_all_minimizing_partitions
end
end SparsePartition.RealPower
