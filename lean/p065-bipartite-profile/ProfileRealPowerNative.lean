import ProfileRealPowerFormula
import ProfileStrictGraph
import Mathlib.Data.List.MinMax

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower

-- Shape generation is executable, independent of the real exponent.
instance rowOK_dec (k m a z d e : ℕ) : Decidable (rowOK k m a z d e) := by
  unfold rowOK
  infer_instance

def rowOf (k m a z : ℕ) : Option (ℕ×ℕ×ℕ) :=
  let t := k-a/m-1
  let b := a-(a/m)*m-z
  let d := if t=0 then 0 else b/t
  let e := if t=0 then 0 else b%t
  if rowOK k m a z d e then some (z,d,e) else none

def rows (k m a : ℕ) : List (ℕ×ℕ×ℕ) :=
  (List.range (m/2+1)).filterMap (rowOf k m a)

lemma rowOf_sound {k m a z u d e : ℕ} (h : rowOf k m a z=some (u,d,e)) :
    z=u ∧ rowOK k m a u d e := by
  let t := k-a/m-1
  let b := a-(a/m)*m-z
  let d0 := if t=0 then 0 else b/t
  let e0 := if t=0 then 0 else b%t
  change (if rowOK k m a z d0 e0 then some (z,d0,e0) else none)=some (u,d,e) at h
  by_cases hr : rowOK k m a z d0 e0
  · rw [if_pos hr] at h
    have heq := Option.some.inj h
    have h1 : z=u := congrArg Prod.fst heq
    have h2 : d0=d := congrArg (fun q : ℕ×ℕ×ℕ => q.2.1) heq
    have h3 : e0=e := congrArg (fun q : ℕ×ℕ×ℕ => q.2.2) heq
    exact ⟨h1,h1 ▸ h2 ▸ h3 ▸ hr⟩
  · rw [if_neg hr] at h
    contradiction

lemma rowOf_complete {k m a z d e : ℕ} (h : rowOK k m a z d e) :
    rowOf k m a z=some (z,d,e) := by
  let t := k-a/m-1
  let b := a-(a/m)*m-z
  have h' := h
  change _ ∧ _ ∧ _ ∧ _ ∧ (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧
    a=(a/m)*m+z+t*d+e ∧ z+t*d+e<m at h'
  obtain ⟨_,_,_,_,hz,ht,ha,_⟩ := h'
  have hb : b=t*d+e := by dsimp [b]; omega
  have hd : (if t=0 then 0 else b/t)=d := by
    by_cases ht' : t=0
    · simp [ht',(hz ht').1]
    · simp [ht',div_exact (by omega : t>0) (ht (by omega)) (by simpa [Nat.mul_comm] using hb : b=d*t+e)]
  have he : (if t=0 then 0 else b%t)=e := by
    by_cases ht' : t=0
    · simp [ht',(hz ht').2]
    · simp only [ht',if_false]
      have hd' : b/t=d := by simpa [ht'] using hd
      have hh := Nat.mod_add_div b t
      rw [hd'] at hh
      omega
  unfold rowOf
  change (if rowOK k m a z (if t=0 then 0 else b/t) (if t=0 then 0 else b%t)
    then some (z, (if t=0 then 0 else b/t), (if t=0 then 0 else b%t)) else none)=_
  rw [hd,he,if_pos h]

noncomputable def lowValues (p : ℝ) (k m a : ℕ) : List ℝ :=
  (if a=k*m then [0] else []) ++ (rows k m a).map (fun (z,d,e) => rowCost p k m a z d e)

noncomputable def values (p : ℝ) (k m a : ℕ) : List ℝ :=
  lowValues p k m a ++ lowValues p k m (k*m-a)

theorem lowValues_iff {p c : ℝ} {k m a : ℕ} :
    c∈lowValues p k m a ↔ lowCandidate p k m a c := by
  rw [lowValues,List.mem_append]
  constructor
  · rintro (h|h)
    · by_cases ha : a=k*m
      · exact Or.inl ⟨ha,by simpa [ha] using h⟩
      · simp [ha] at h
    · obtain ⟨⟨z,d,e⟩,hm,hc⟩ := List.mem_map.mp h
      obtain ⟨u,hu,hrow⟩ := List.mem_filterMap.mp hm
      exact Or.inr ⟨z,d,e,(rowOf_sound hrow).2,hc.symm⟩
  · rintro (⟨ha,hc⟩|⟨z,d,e,h,hc⟩)
    · left; simp [ha,hc]
    · right
      apply List.mem_map.mpr
      have hz : 2*z≤m := h.2.1
      exact ⟨(z,d,e),List.mem_filterMap.mpr ⟨z,List.mem_range.mpr (by omega),rowOf_complete h⟩,hc.symm⟩

theorem values_iff {p c : ℝ} {k m a : ℕ} :
    c∈values p k m a ↔ candidate p k m a c := by
  simp only [values,List.mem_append,lowValues_iff,candidate]

theorem linear_candidate_bound (p : ℝ) (k m a : ℕ) :
    (values p k m a).length≤2*(m/2+2) := by
  have h (b : ℕ) : (lowValues p k m b).length≤m/2+2 := by
    have h' := List.length_filterMap_le (rowOf k m b) (List.range (m/2+1))
    simp only [List.length_range] at h'
    unfold lowValues rows
    rw [List.length_append,List.length_map]
    split <;> simp_all <;> omega
  unfold values
  rw [List.length_append]
  have h1:=h a
  have h2:=h (k*m-a)
  omega

noncomputable def minimumValue (p : ℝ) (k m a : ℕ) : Option ℝ :=
  if a≤k*m then (values p k m a).min? else none
noncomputable def maxValues (p : ℝ) (k m : ℕ) : List ℝ :=
  (List.range (k*m+1)).filterMap (minimumValue p k m)
noncomputable def maximumValue (p : ℝ) (k m : ℕ) : Option ℝ := (maxValues p k m).max?

section Graph
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
noncomputable def graphCost (p : ℝ) (G : SimpleGraph (A ⊕ B)) (part : A ⊕ B→C) : ℝ :=
  ∑ i,(↑(partEdges G part i):ℝ)^p

lemma complete_cost (p : ℝ) (part : A ⊕ B→C) (m : ℕ) (h : balanced m part) :
    graphCost p (completeBipartiteGraph A B) part=cost m p (leftCount part) := by
  unfold graphCost cost
  apply Finset.sum_congr rfl
  intro i _
  have h' := part_counts part i
  have hm := h i
  have he : rightCount part i=m-leftCount part i := by omega
  rw [complete_part_edges,he,Nat.cast_mul,Nat.cast_sub (show leftCount part i≤m by omega)]
  rfl

lemma graphCost_mono {p : ℝ} (hp : 1≤p) {G H : SimpleGraph (A ⊕ B)} (hle : G≤H)
    (part : A ⊕ B→C) : graphCost p G part≤graphCost p H part := by
  unfold graphCost
  apply Finset.sum_le_sum
  intro i _
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast part_edges_mono hle part i) (by linarith)

end Graph

theorem native_minimum {k m a : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p) (ha : a≤k*m) :
    ∃ c, minimumValue p k m a=some c ∧
      (∃ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q ∧
        graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q=c) ∧
      ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
        c≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q := by
  obtain ⟨c,hcand,hmin,⟨x,hx,hcx⟩,hall⟩ := exact_minimum hm hp ha
  have he : (values p k m a).min?=some c :=
    List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,fun d hd=>hmin d (values_iff.mp hd)⟩
  obtain ⟨q,hq,hqx,_⟩ := quota_balanced hx
  refine ⟨c,by simp [minimumValue,ha,he],⟨q,hq,?_⟩,?_⟩
  · rw [complete_cost p q m hq,hqx,hcx]
  · intro v hv
    rw [complete_cost p v m hv]
    exact hall _ (by simpa using (complete_quota v m hv).1)

theorem original_bipartite_maximum {k m : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p) :
    ∃ c, maximumValue p k m=some c ∧
      (∀ a≤k*m,∀ G : SimpleGraph (Fin a ⊕ Fin (k*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (k*m-a)) →
        ∃ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q ∧ graphCost p G q≤c) ∧
      (∃ a≤k*m,
        (∃ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q ∧
          graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q=c) ∧
        ∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
          c≤graphCost p (completeBipartiteGraph (Fin a) (Fin (k*m-a))) q) := by
  have hne : maxValues p k m≠[] := by
    obtain ⟨c,hc,_,_⟩ := native_minimum hm hp (a:=0) (by omega)
    exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨0,List.mem_range.mpr (by omega),hc⟩ : c∈maxValues p k m)
  let c := (maxValues p k m).max hne
  have hc : (maxValues p k m).max?=some c := List.max?_eq_some_max hne
  have hmax := List.max?_eq_some_iff.mp hc
  refine ⟨c,hc,?_,?_⟩
  · intro a ha G hG
    obtain ⟨d,hd,⟨q,hq,hqc⟩,_⟩ := native_minimum hm hp ha
    have hdmem : d∈maxValues p k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
    exact ⟨q,hq,(graphCost_mono hp hG q).trans (hqc.trans_le (hmax.2 _ hdmem))⟩
  · obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hmax.1
    have ha' : a≤k*m := by have := List.mem_range.mp ha; omega
    obtain ⟨d,hd,hq,hall⟩ := native_minimum hm hp ha'
    have hdc : d=c := Option.some.inj (hd.symm.trans he)
    subst d
    exact ⟨a,ha',hq,hall⟩

#print axioms native_minimum
#print axioms original_bipartite_maximum
#print axioms linear_candidate_bound
end SparsePartition.RealPower
