import ProfileAllShoreInner
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Pure mass and full/empty entries. Feasibility determines their
multiplicities; no labels are discarded. -/
theorem pure_quota_no_cutoff {k r m : ℕ} {p : ℝ}
    (hm : 0<m) (hp : 1≤p) (hr : r≤k) :
    minimumValue p k m (r*m)=some 0 ∧
      ∀ x : Fin k→ℕ, feasible m (r*m) x →
      (costOnlyMinimal m (r*m) p x ↔ ∀ i,x i=0 ∨ x i=m) := by
  let e : Fin k ≃ Fin r ⊕ Fin (k-r) := slotEquiv (by omega)
  let z := slotLift m e (fun _=>0)
  have hz : feasible m (r*m) z := by
    have h : feasible m 0 (fun _ : Fin (k-r)=>0) := by constructor <;> simp
    simpa [z] using slotLift_feasible e le_rfl h
  have hzc : cost m p z=0 := by
    dsimp [z]
    rw [slotLift_cost,full_cost m hp,mul_zero,zero_add]
    simp [cost,zero_cost hp]
  have hnon (x : Fin k→ℕ) (hx : feasible m (r*m) x) : 0≤cost m p x := by
    unfold cost
    exact Finset.sum_nonneg (fun i _=>general_cost_nonneg (hx.1 i))
  have hopt : costOnlyMinimal m (r*m) p z := ⟨hz,by intro x hx; rw [hzc]; exact hnon x hx⟩
  have hv := (costOnly_minimum_iff hm hp hz).mp hopt
  rw [hzc] at hv
  refine ⟨hv,?_⟩
  intro x hx
  constructor
  · intro H i
    by_contra! h
    have hg : 0<g m (x i) := by
      unfold g
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h.1)
        (sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne (hx.1 i) h.2))
    have hf : 0<F m p (x i) := Real.rpow_pos_of_pos hg _
    have hterm : F m p (x i)≤cost m p x :=
      Finset.single_le_sum (fun j _=>general_cost_nonneg (hx.1 j)) (Finset.mem_univ i)
    have hmin := H.2 z hz
    rw [hzc] at hmin
    linarith
  · intro h
    refine ⟨hx,?_⟩
    have H : cost m p x=0 := by
      unfold cost
      apply Finset.sum_eq_zero
      intro i _
      rcases h i with he|he
      · rw [he,Nat.cast_zero,zero_cost hp]
      · rw [he,full_cost m hp]
    intro y hy
    rw [H]; exact hnon y hy

lemma costOnly_flip_iff {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (ha : a≤k*m) (hx : feasible m a x) :
    costOnlyMinimal m a p x ↔ costOnlyMinimal m (k*m-a) p (complement m x) := by
  constructor
  · intro H
    simpa only [Fintype.card_fin] using costOnly_complement H
  · intro H
    have H' := costOnly_complement H
    rw [Fintype.card_fin,show k*m-(k*m-a)=a by omega,complement_twice hx.1] at H'
    exact H'

def outerOptimalShape {k : ℕ} (p : ℝ) (m a : ℕ) (x : Fin k→ℕ) : Prop :=
  (outerRoundedShape a x ∧ generalBalancedScore p m k a≤F m p a) ∨
    (outerSingletonShape a x ∧ F m p a≤generalBalancedScore p m k a)

def allShoreScore (p : ℝ) (k m a : ℕ) : ℝ :=
  if a%m=0 then 0
  else if a≤m then generalOuterScore p k m a
  else if k*m-a≤m then generalOuterScore p k m (k*m-a)
  else min (generalBalancedScore p m (k-a/m) (a%m))
    (generalBalancedScore p m (a/m+1) (m-a%m))

def allShoreOptimalShape {k : ℕ} (p : ℝ) (m a : ℕ) (x : Fin k→ℕ) : Prop :=
  if a%m=0 then ∀ i,x i=0 ∨ x i=m
  else if a≤m then outerOptimalShape p m a x
  else if k*m-a≤m then outerOptimalShape p m (k*m-a) (complement m x)
  else
    (liftedRoundedShape m (a/m) (k-a/m) (a%m) x ∧
      generalBalancedScore p m (k-a/m) (a%m)≤
        generalBalancedScore p m (a/m+1) (m-a%m)) ∨
    (liftedRoundedShape m (k-a/m-1) (a/m+1) (m-a%m) (complement m x) ∧
      generalBalancedScore p m (a/m+1) (m-a%m)≤
        generalBalancedScore p m (k-a/m) (a%m))

/-- Exact scalar value AND all ordinary minimizing quota vectors, for
every fixed shore of every complete bipartite graph of order k*m.
Neither a size cutoff nor a lexicographic tie rule is imposed. -/
theorem all_shore_quota_five_halves {k m a : ℕ} {p : ℝ}
    (hk : 3≤k) (hm : 0<m) (hp : (5:ℝ)/2≤p) (ha : a≤k*m) :
    minimumValue p k m a=some (allShoreScore p k m a) ∧
      ∀ x : Fin k→ℕ, feasible m a x →
        (costOnlyMinimal m a p x ↔ allShoreOptimalShape p m a x) := by
  have hp1 : 1≤p := by linarith
  let r:=a/m
  let b:=a%m
  let t:=k-r
  have hb : b<m := Nat.mod_lt _ hm
  have heq : a=r*m+b := by
    dsimp [r,b]
    have H := Nat.mod_add_div a m
    rw [Nat.mul_comm m (a/m),add_comm] at H
    exact H.symm
  have hrle : r≤k := by
    by_contra! H
    have H' := Nat.mul_le_mul_right m (show k+1≤r by omega)
    rw [Nat.add_mul,Nat.one_mul] at H'
    omega
  have hkt : r+t=k := by dsimp [t]; omega
  by_cases hzero : a%m=0
  · simp only [allShoreScore,allShoreOptimalShape,if_pos hzero]
    have hb0 : b=0 := hzero
    have h : a=r*m := by omega
    have H := pure_quota_no_cutoff hm hp1 hrle
    rwa [←h] at H
  simp only [allShoreScore,allShoreOptimalShape,if_neg hzero]
  by_cases hleft : a≤m
  · simp only [if_pos hleft,outerOptimalShape]
    exact outer_quota_no_cutoff hp hk hm hleft
  simp only [if_neg hleft]
  by_cases hright : k*m-a≤m
  · simp only [if_pos hright,outerOptimalShape]
    obtain ⟨hv,hq⟩ := outer_quota_no_cutoff hp hk hm hright
    refine ⟨(general_argmax_flip ha).mpr hv,?_⟩
    intro x hx
    have hy : feasible m (k*m-a) (complement m x) := by
      simpa only [Fintype.card_fin] using complement_feasible hx
    exact (costOnly_flip_iff ha hx).trans (hq _ hy)
  simp only [if_neg hright]
  have hb0 : 0<b := by dsimp [b]; omega
  have hr : 0<r := Nat.div_pos (by omega : m≤a) hm
  have ht : 0<t := by
    by_contra! H
    have he : r=k := by dsimp [t] at H; omega
    rw [he] at heq
    omega
  have ht2 : 2≤t := by
    by_contra! H
    have he : t=1 := by omega
    have H' := interior_complement_mass ht hb hkt
    rw [he,show 1-1=0 by decide,zero_mul,zero_add,←heq] at H'
    omega
  have H := inner_quota_no_cutoff hm hp hr ht2 hb0 hb hkt
  dsimp only at H
  rw [←heq] at H
  exact H

/-- Original complete-graph ordinary minimization is precisely the
ordinary minimization of the actual left counts. -/
theorem complete_graph_ordinary_iff {k m a : ℕ} {p : ℝ}
    {q : Fin a ⊕ Fin (k*m-a)→Fin k} (hq : balanced m q) :
    (∀ v : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m v →
      graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
      graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) v) ↔
      costOnlyMinimal m a p (leftCount q) := by
  have hqf : feasible m a (leftCount q) := by simpa using (complete_quota q m hq).1
  constructor
  · intro h
    refine ⟨hqf,?_⟩
    intro x hx
    obtain ⟨v,hv,hvc,_⟩ := quota_balanced hx
    simpa only [complete_cost p q m hq,complete_cost p v m hv,hvc] using h v hv
  · intro h v hv
    rw [complete_cost p q m hq,complete_cost p v m hv]
    exact h.2 _ (by simpa using (complete_quota v m hv).1)

theorem all_shore_partitions_five_halves {k m a : ℕ} {p : ℝ}
    (hk : 3≤k) (hm : 0<m) (hp : (5:ℝ)/2≤p) (ha : a≤k*m) :
    minimumValue p k m a=some (allShoreScore p k m a) ∧
      ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
        ((∀ v : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m v →
          graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q≤
          graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) v) ↔
          allShoreOptimalShape p m a (leftCount q)) := by
  obtain ⟨hv,hq⟩ := all_shore_quota_five_halves hk hm hp ha
  refine ⟨hv,?_⟩
  intro q hqb
  exact (complete_graph_ordinary_iff hqb).trans
    (hq _ (by simpa using (complete_quota q m hqb).1))

#print axioms pure_quota_no_cutoff
#print axioms costOnly_flip_iff
#print axioms all_shore_quota_five_halves
#print axioms complete_graph_ordinary_iff
#print axioms all_shore_partitions_five_halves
end
end SparsePartition.RealPower
