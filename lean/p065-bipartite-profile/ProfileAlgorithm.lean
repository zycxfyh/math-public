import ProfileGraph
import Mathlib.Data.List.MinMax

open scoped BigOperators
open SimpleGraph
namespace SparsePartition

def lowValue (k m a z : ℕ) : Option ℤ :=
  let r := a/m
  let t := k-r-1
  let b := a-r*m-z
  let d := if t=0 then 0 else b/t
  let e := if t=0 then 0 else b%t
  if r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
      a=r*m+z+t*d+e ∧ z+t*d+e<m
  then some (f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1))
  else none

def lowValues (k m a : ℕ) : List ℤ :=
  (if a=k*m then [0] else []) ++
    (List.range (m/2+1)).filterMap (lowValue k m a)
def values (k m a : ℕ) : List ℤ := lowValues k m a ++ lowValues k m (k*m-a)
def minimumValue (k m a : ℕ) : Option ℤ := if a≤k*m then (values k m a).min? else none
def maxValues (k m : ℕ) : List ℤ := (List.range (k*m+1)).filterMap (minimumValue k m)
def maximumValue (k m : ℕ) : Option ℤ := (maxValues k m).max?

lemma low_value_sound {k m a z : ℕ} {c : ℤ} (h : lowValue k m a z=some c) :
    lowCandidate k m a c := by
  let r := a/m
  let t := k-r-1
  let b := a-r*m-z
  let d := if t=0 then 0 else b/t
  let e := if t=0 then 0 else b%t
  let P := r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
      a=r*m+z+t*d+e ∧ z+t*d+e<m
  change (if P then some (f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1)) else none)=some c at h
  by_cases hp : P
  · rw [if_pos hp] at h
    obtain ⟨hr,hz,hd,he,ha,hb⟩ := hp
    right
    refine ⟨r,z,d,e,hr,rfl,hz,hd,he,?_⟩
    change (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+z+t*d+e ∧ z+t*d+e<m ∧
      c=f m z+(t-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1)
    refine ⟨fun ht=>by simp [d,e,ht],fun ht=>by simpa [e,show t≠0 by omega] using Nat.mod_lt b ht,ha,hb,?_⟩
    exact (Option.some.inj h).symm
  · rw [if_neg hp] at h
    contradiction

lemma low_value_complete {k m a c : ℕ} {r z d e : ℕ}
    (hr : r<k) (hdiv : r=a/m) (hz : 2*z≤m) (hd : 2*d≤m)
    (he : e>0→2*(d+1)≤m)
    (h : let t := k-r-1
      (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+z+t*d+e ∧ z+t*d+e<m) :
    lowValue k m a z=some (f m z+((k-r-1)-e:ℕ)*f m d+(e:ℤ)*f m (↑d+1)) := by
  let t := k-r-1
  change (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+z+t*d+e ∧ z+t*d+e<m at h
  obtain ⟨hzero,hpos,ha,hb⟩ := h
  have hrem : a-r*m-z=t*d+e := by omega
  have hD : (if t=0 then 0 else (a-r*m-z)/t)=d := by
    by_cases ht : t=0
    · simp [ht,(hzero ht).1]
    · simp [ht,div_exact (by omega : t>0) (hpos (by omega)) (by simpa [Nat.mul_comm] using hrem : a-r*m-z=d*t+e)]
  have hE : (if t=0 then 0 else (a-r*m-z)%t)=e := by
    by_cases ht : t=0
    · simp [ht,(hzero ht).2]
    · simp only [ht,if_false]
      have hdd : (a-r*m-z)/t=d := by simpa [ht] using hD
      have hh := Nat.mod_add_div (a-r*m-z) t
      rw [hdd] at hh
      omega
  unfold lowValue
  rw [← hdiv]
  dsimp only
  change (if r<k ∧ 2*z≤m ∧ 2*(if t=0 then 0 else (a-r*m-z)/t)≤m ∧
      ((if t=0 then 0 else (a-r*m-z)%t)>0→2*((if t=0 then 0 else (a-r*m-z)/t)+1)≤m) ∧
      a=r*m+z+t*(if t=0 then 0 else (a-r*m-z)/t)+(if t=0 then 0 else (a-r*m-z)%t) ∧
      z+t*(if t=0 then 0 else (a-r*m-z)/t)+(if t=0 then 0 else (a-r*m-z)%t)<m
    then some (f m z+(t-(if t=0 then 0 else (a-r*m-z)%t):ℕ)*f m ↑(if t=0 then 0 else (a-r*m-z)/t : ℕ)+
       ↑(if t=0 then 0 else (a-r*m-z)%t : ℕ)*f m (↑(if t=0 then 0 else (a-r*m-z)/t : ℕ)+1))
    else none)=_

  rw [hD,hE,if_pos ⟨hr,hz,hd,he,ha,hb⟩]

theorem low_values_iff {k m a : ℕ} {c : ℤ} :
    c ∈ lowValues k m a ↔ lowCandidate k m a c := by
  constructor
  · intro h
    rw [lowValues,List.mem_append] at h
    rcases h with h|h
    · by_cases hp : a=k*m
      · left; simp [hp] at h; exact ⟨hp,h⟩
      · simp [hp] at h
    · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp h
      exact low_value_sound hz
  · intro h
    rw [lowValues,List.mem_append]
    rcases h with ⟨ha,hc⟩|⟨r,z,d,e,hr,hdiv,hz,hd,he,h⟩
    · left; simp [ha,hc]
    · right
      obtain ⟨hzero,hpos,ha,hb,hc⟩ := h
      rw [hc]
      apply List.mem_filterMap.mpr
      refine ⟨z,List.mem_range.mpr (by omega),?_⟩
      exact low_value_complete (c:=0) hr hdiv hz hd he ⟨hzero,hpos,ha,hb⟩

theorem values_iff {k m a : ℕ} {c : ℤ} :
    c∈values k m a ↔ candidate k m a c := by
  simp only [values,List.mem_append,low_values_iff,candidate]

theorem linear_candidate_bound (k m a : ℕ) :
    (values k m a).length≤2*(m/2+2) := by
  have hl : ∀ a, (lowValues k m a).length≤m/2+2 := by
    intro a
    have h := List.length_filterMap_le (lowValue k m a) (List.range (m/2+1))
    simp only [List.length_range] at h
    unfold lowValues
    rw [List.length_append]
    split <;> simp_all <;> omega
  unfold values
  rw [List.length_append]
  have h₁ := hl a
  have h₂ := hl (k*m-a)
  omega

theorem native_minimum {k m a : ℕ} (hk : k>0) (hm : m>0) (ha : a≤k*m) :
    ∃ c, minimumValue k m a=some c ∧
      (∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
        graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p=c) ∧
      ∀ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p →
        c≤graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p := by
  obtain ⟨c,hc,hmin,hp,hall⟩ := original_complete_bipartite_exact hk hm ha
  have he : (values k m a).min?=some c := List.min?_eq_some_iff.mpr
    ⟨values_iff.mpr hc,fun d hd=>hmin d (values_iff.mp hd)⟩
  exact ⟨c,by simp [minimumValue,ha,he],hp,hall⟩

/-- Exact max of the minima over all complete bipartite graphs on km
    vertices. All finite candidate rows are native graph partitions. -/
theorem native_maximum {k m : ℕ} (hk : k>0) (hm : m>0) :
    ∃ c, maximumValue k m=some c ∧
      (∀ a≤k*m, ∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
        graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p≤c) ∧
      (∃ a≤k*m,
        (∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
          graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p=c) ∧
        ∀ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p →
          c≤graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p) := by
  have hne : maxValues k m≠[] := by
    obtain ⟨c,hc,_,_⟩ := native_minimum hk hm (a:=0) (by omega)
    exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨0,List.mem_range.mpr (by omega),hc⟩ : c∈maxValues k m)
  let c := (maxValues k m).max hne
  have hc : (maxValues k m).max?=some c := List.max?_eq_some_max hne

  have hmax := List.max?_eq_some_iff.mp hc
  refine ⟨c,hc,?_,?_⟩
  · intro a ha
    obtain ⟨d,hd,⟨p,hp,hpc⟩,_⟩ := native_minimum hk hm ha
    have hdmem : d∈maxValues k m := List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hd⟩
    exact ⟨p,hp,hpc.trans_le (hmax.2 _ hdmem)⟩
  · obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hmax.1
    have ha' : a≤k*m := by have := List.mem_range.mp ha; omega
    obtain ⟨d,hd,hp,hall⟩ := native_minimum hk hm ha'
    have : d=c := Option.some.inj (hd.symm.trans he)
    subst d
    exact ⟨a,ha',hp,hall⟩

end SparsePartition
