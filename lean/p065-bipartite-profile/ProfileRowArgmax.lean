import ProfileRowBlock

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Access the existing native minimum option on its proved inhabited
domain, rather than asserting a new numerical minimum. -/
def nativeShoreScore (p : ℝ) (k m a : ℕ) : ℝ :=
  (minimumValue p k m a).getD 0

lemma nativeShoreScore_some {p : ℝ} {k m a : ℕ} (hm : 0<m)
    (hp : 1≤p) (ha : a≤k*m) :
    minimumValue p k m a=some (nativeShoreScore p k m a) := by
  obtain ⟨c,hc,_,_⟩ := native_minimum hm hp ha
  simp [nativeShoreScore,hc]

lemma nativeShoreScore_flip {p : ℝ} {k m a : ℕ} (hm : 0<m)
    (hp : 1≤p) (ha : a≤k*m) :
    nativeShoreScore p k m a=nativeShoreScore p k m (k*m-a) := by
  have H := (general_argmax_flip ha).mp (nativeShoreScore_some hm hp ha)
  exact Option.some.inj (H.symm.trans
    (nativeShoreScore_some hm hp (Nat.sub_le _ _)))

lemma nativeShoreScore_small {p : ℝ} {k m a : ℕ} (hm : 0<m)
    (hp : 1≤p) (ha : a≤k*m) :
    nativeShoreScore p k m a=nativeShoreScore p k m (min a (k*m-a)) := by
  rcases le_total a (k*m-a) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; exact nativeShoreScore_flip hm hp ha

/-- This certificate applies to ANY future native finite-shore score
reduction, not only balanced or one-exception branch scores. -/
structure NativeShoreArgmax (p : ℝ) (k m : ℕ) (S : Finset ℕ) (c : ℝ) : Prop where
  nonempty : S.Nonempty
  half : ∀ a∈S,2*a≤k*m
  attained : ∃ a∈S,nativeShoreScore p k m a=c
  upper : ∀ a∈S,nativeShoreScore p k m a≤c
  positive : 0<c
  optimum : maximumValue p k m=some c
  shore_iff : ∀ a≤k*m,minimumValue p k m a=some c ↔
    min a (k*m-a)∈S ∧ nativeShoreScore p k m (min a (k*m-a))=c

theorem nativeShoreArgmax_of_cover {p : ℝ} {k m : ℕ} {S : Finset ℕ}
    (hm : 0<m) (hp : 1≤p)
    (hhalf : ∀ a∈S,2*a≤k*m)
    (hpos : ∃ a∈S,0<nativeShoreScore p k m a)
    (hcover : ∀ a, 2*a≤k*m → ∃ b∈S,
      nativeShoreScore p k m a≤nativeShoreScore p k m b ∧
      (nativeShoreScore p k m a=nativeShoreScore p k m b → a∈S)) :
    ∃ c,NativeShoreArgmax p k m S c := by
  classical
  let M:=nativeShoreScore p k m
  obtain ⟨w,hw,hwp⟩ := hpos
  have hne : S.Nonempty := ⟨w,hw⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S M hne
  let c:=M a
  have hupper (b : ℕ) (hb : b≤k*m) : M b≤c := by
    let z:=min b (k*m-b)
    have hz : 2*z≤k*m := by dsimp [z]; omega
    obtain ⟨t,ht,hzT,_⟩ := hcover z hz
    have hf : M b=M z := nativeShoreScore_small hm hp hb
    rw [hf]
    exact hzT.trans (hmax t ht)
  have hpositive : 0<c := hwp.trans_le (hmax w hw)
  have hopt : maximumValue p k m=some c := by
    apply List.max?_eq_some_iff.mpr
    constructor
    · exact List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by have H:=hhalf a ha; omega),
        nativeShoreScore_some hm hp (by have H:=hhalf a ha; omega)⟩
    · intro d hd
      obtain ⟨b,hb,hbd⟩ := List.mem_filterMap.mp hd
      have hb' : b≤k*m := by have H:=List.mem_range.mp hb; omega
      have he := Option.some.inj (hbd.symm.trans (nativeShoreScore_some hm hp hb'))
      rw [he]
      exact hupper b hb'
  refine ⟨c,⟨hne,hhalf,⟨a,ha,rfl⟩,hmax,hpositive,hopt,?_⟩⟩
  intro b hb
  let z:=min b (k*m-b)
  have hz : 2*z≤k*m := by dsimp [z]; omega
  have hflip : M b=M z := nativeShoreScore_small hm hp hb
  have hv := nativeShoreScore_some hm hp hb
  change minimumValue p k m b=some (M b) at hv
  rw [hv,hflip]
  simp only [Option.some.injEq]
  constructor
  · intro he
    obtain ⟨t,ht,hzT,htie⟩ := hcover z hz
    have hT : M t≤c := hmax t ht
    have hEq : M z=M t := le_antisymm hzT (by rwa [he])
    exact ⟨htie hEq,he⟩
  · exact fun H=>H.2

theorem nativeShoreArgmax_graph {p c : ℝ} {k m a : ℕ} {S : Finset ℕ}
    (hk : 0<k) (hm : 2≤m) (hp : 1≤p) (ha : a≤k*m)
    (H : NativeShoreArgmax p k m S c)
    {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hG : G≤completeBipartiteGraph (Fin a) (Fin (k*m-a))) :
    (∀ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q →
      c^(1/p:ℝ)≤graphNorm p G q) ↔
        G=completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧
        min a (k*m-a)∈S ∧ nativeShoreScore p k m (min a (k*m-a))=c := by
  rw [bipartite_norm_extremizer_iff hk hm hp ha hG H.optimum,H.shore_iff a ha]

/-- Geometry of candidates depends only on valid crossing indices, not on
the previous B-specific crossing score. Reuse existing candidate set. -/
lemma rowCandidates_half {k m : ℕ} {j : ℕ→ℕ}
    (hj : ∀ r<k/2,j r<m) : ∀ a∈shoreCandidates k m j,2*a≤k*m := by
  classical
  intro a ha
  unfold shoreCandidates at ha
  rcases Finset.mem_union.mp ha with hB|hC
  · unfold shoreCandidateBase at hB
    obtain ⟨⟨r,q⟩,_,rfl⟩ := Finset.mem_image.mp hB
    have hr := r.isLt
    have hx := hj r.val hr
    let b:=j r.val+if q then 1 else 0
    have hb : b≤m := by cases q <;> simp [b] <;> omega
    change 2*(r.val*m+b)≤k*m
    have h : r.val*m+b≤(r.val+1)*m := by rw [Nat.add_mul,Nat.one_mul]; omega
    calc
      _ ≤ 2*((r.val+1)*m) := Nat.mul_le_mul_left 2 h
      _ = (2*(r.val+1))*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right m (by omega)
  · by_cases h : k%2=1
    · rw [if_pos h,Finset.mem_singleton] at hC
      rw [hC]
      calc
        _ = (2*(k/2))*m+2*(m/2) := by ring
        _ ≤ (2*(k/2))*m+m := Nat.add_le_add_left (by omega) _
        _ = (2*(k/2)+1)*m := by ring
        _ = k*m := by congr 1; omega
    · simp [h] at hC

lemma rowBlock_candidate_covers {p : ℝ} {k m r b : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : 1≤p) (hr : r<k/2)
    (hc : rowBlockCross p k m r (j r)) (hb : b≤m) :
    ∃ c∈shoreCandidates k m j,
      nativeShoreScore p k m (r*m+b)≤nativeShoreScore p k m c ∧
      (nativeShoreScore p k m (r*m+b)=nativeShoreScore p k m c →
        r*m+b∈shoreCandidates k m j) := by
  let M:=nativeShoreScore p k m
  have H := rowBlock_local hk hm hp (by omega : r+2≤k) hc hb
  change M (r*m+b)≤max (M (r*m+j r)) (M (r*m+(j r+1))) ∧
    (M (r*m+b)=max (M (r*m+j r)) (M (r*m+(j r+1))) → b=j r ∨ b=j r+1) at H
  have hP := shoreCandidate_pair (m:=m) j hr
  rcases le_total (M (r*m+j r)) (M (r*m+(j r+1))) with h|h
  · simp only [max_eq_right h] at H
    refine ⟨_,hP.2,H.1,?_⟩
    intro he
    rcases H.2 he with eq|eq
    · rw [eq]; exact hP.1
    · rw [eq]; exact hP.2
  · simp only [max_eq_left h] at H
    refine ⟨_,hP.1,H.1,?_⟩
    intro he
    rcases H.2 he with eq|eq
    · rw [eq]; exact hP.1
    · rw [eq]; exact hP.2

lemma rowCandidates_positive {p : ℝ} {k m : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : 1≤p)
    (hc : ∀ r<k/2,rowBlockCross p k m r (j r)) :
    ∃ c∈shoreCandidates k m j,0<nativeShoreScore p k m c := by
  obtain ⟨c,hc',hbound,_⟩ := rowBlock_candidate_covers (r:=0) (b:=1)
    hk hm hp (by omega : 0<k/2) (hc 0 (by omega)) (by omega : 1≤m)
  simp only [Nat.zero_mul,zero_add] at hbound
  have hv : nativeShoreScore p k m 1=min (rowLowMin p k m 1) (F m p 1) := by
    have H := rowBlock_value (r:=0) (b:=1) hk hm hp (by omega) (by omega)
    simpa [nativeShoreScore,rowBlockA,rowBlockD] using
      congrArg (fun v : Option ℝ=>v.getD 0) H
  have hL := rowLowMin_strict (p:=p) hm (by omega : 2≤k) hp 0 1 (by omega) (by omega)
  rw [rowLowMin_zero hm (by omega : 2≤k) hp] at hL
  have hF : 0<F m p 1 := by
    unfold F g
    have H : (2:ℝ)≤m := by exact_mod_cast hm
    exact Real.rpow_pos_of_pos (by nlinarith) _
  have hP : 0<nativeShoreScore p k m 1 := by rw [hv]; exact lt_min hL hF
  exact ⟨c,hc',hP.trans_le hbound⟩

lemma rowCenter_value {p : ℝ} {k m b : ℕ} (hk : 3≤k) (hm : 2≤m)
    (hp : 1≤p) (ho : k%2=1) (hb : b≤m/2) :
    nativeShoreScore p k m (k/2*m+b)=rowLowMin p (k/2+1) m b := by
  have H := rowBlock_value (r:=k/2) (b:=b) hk hm hp (by omega) (by omega)
  unfold rowBlockA rowBlockD at H
  rw [if_neg (by omega : k/2≠0),show k-k/2=k/2+1 by omega] at H
  have hB := rowLowMin_weak hm (by omega : 2≤k/2+1) hp
    (show b≤m-b by omega) (by omega : m-b≤m)
  rw [min_eq_left hB] at H
  simp [nativeShoreScore,H]

theorem rowCandidates_cover {p : ℝ} {k m a : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : 1≤p)
    (hc : ∀ r<k/2,rowBlockCross p k m r (j r))
    (ha : 2*a≤k*m) :
    ∃ c∈shoreCandidates k m j,nativeShoreScore p k m a≤nativeShoreScore p k m c ∧
      (nativeShoreScore p k m a=nativeShoreScore p k m c → a∈shoreCandidates k m j) := by
  let r:=a/m
  let b:=a%m
  have hb : b<m := Nat.mod_lt _ (by omega)
  have hr : r≤k/2 := shoreScore_div_le_half (by omega) ha
  have hmass : a=r*m+b := by
    dsimp [r,b]
    have H := Nat.mod_add_div a m
    rw [Nat.mul_comm m (a/m),add_comm] at H
    exact H.symm
  rcases lt_or_eq_of_le hr with hR|hR
  · obtain ⟨c,hmC,hv,he⟩ := rowBlock_candidate_covers hk hm hp hR (hc r hR) hb.le
    rw [←hmass] at hv he
    exact ⟨c,hmC,hv,he⟩
  · have hkm : k*m=(2*(k/2))*m+(k%2)*m := by
      rw [←Nat.add_mul]; congr 1; omega
    have h2a : 2*a=(2*(k/2))*m+2*b := by rw [hmass,hR]; ring
    have h2b : 2*b≤(k%2)*m := by rw [h2a,hkm] at ha; omega
    by_cases ho : k%2=1
    · have hbh : b≤m/2 := by rw [ho,Nat.one_mul] at h2b; omega
      let c:=k/2*m+m/2
      have hv := rowCenter_value hk hm hp ho hbh
      have hmass' : a=k/2*m+b := by simpa [hR] using hmass
      rw [←hmass'] at hv
      have hcV := rowCenter_value (b:=m/2) hk hm hp ho le_rfl
      change nativeShoreScore p k m c=_ at hcV
      refine ⟨c,shoreCandidate_center j ho,?_,?_⟩
      · rw [hv,hcV]
        exact rowLowMin_weak hm (by omega : 2≤k/2+1) hp hbh (by omega)
      · intro he
        have heq : b=m/2 := by
          by_contra! H
          have hn := rowLowMin_strict hm (by omega : 2≤k/2+1) hp b (m/2) (by omega) (by omega)
          rw [hv,hcV] at he
          exact hn.ne he
        have haC : a=c := by rw [hmass,hR,heq]
        rw [haC]; exact shoreCandidate_center j ho
    · have heven : k%2=0 := by omega
      rw [heven,Nat.zero_mul] at h2b
      have hb0 : b=0 := by omega
      have hA : nativeShoreScore p k m a=0 := by
        rw [hmass,hb0,Nat.add_zero,nativeShoreScore,
          (pure_quota_no_cutoff (by omega : 0<m) hp (by omega : r≤k)).1] <;> rfl
      obtain ⟨c,hmC,hpos⟩ := rowCandidates_positive hk hm hp hc
      exact ⟨c,hmC,hA.trans_le hpos.le,fun he=>False.elim (hpos.ne' (he.symm.trans hA))⟩

def rowSearchIndex (p : ℝ) (k m r : ℕ) : ℕ := (rowBlockSearch p k m r).1
def rowSearchTotal (p : ℝ) (k m : ℕ) : ℕ :=
  ∑ r∈Finset.range (k/2),(rowBlockSearch p k m r).2

lemma rowLowValues_length_bound (p : ℝ) (k m b : ℕ) :
    (lowValues p k m b).length≤m/2+2 := by
  have H := List.length_filterMap_le (rowOf k m b) (List.range (m/2+1))
  simp only [List.length_range] at H
  unfold lowValues rows
  rw [List.length_append,List.length_map]
  split <;> simp_all <;> omega

/-- A conservative allocated comparison budget: each midpoint consumes
at most two existing row list scans; each candidate evaluation scans
at most the two original lowValues lists and one maximum comparison.
These are bounds in the arithmetic/exact-real comparison model. -/
def rowAllocatedComparisons (p : ℝ) (k m : ℕ) : ℕ :=
  (2*(m/2+2)+1)*(rowSearchTotal p k m+(shoreCandidates k m (rowSearchIndex p k m)).card)

theorem rowAllocatedComparisons_bound (p : ℝ) (k m d : ℕ) (h : m≤2^d) :
    rowAllocatedComparisons p k m≤(2*(m/2+2)+1)*((k/2)*d+k) := by
  have H : rowSearchTotal p k m≤(k/2)*d := by
    unfold rowSearchTotal
    calc
      _ ≤ ∑ _r∈Finset.range (k/2),d :=
        Finset.sum_le_sum (fun r _=>rowBlock_search_steps p k m r d h)
      _ = _ := by simp
  unfold rowAllocatedComparisons
  exact Nat.mul_le_mul_left _ (Nat.add_le_add H (shoreCandidates_card k m (rowSearchIndex p k m)))

/-- Complete exact candidate reduction at every real p>=1, including the
range where the old explicit B-scores are not true. -/
theorem all_exponent_shore_argmax {p : ℝ} {k m : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : 1≤p) :
    (∀ r<k/2,rowBlockCross p k m r (rowSearchIndex p k m r)) ∧
    (shoreCandidates k m (rowSearchIndex p k m)).card≤k ∧
    (∃ c,NativeShoreArgmax p k m (shoreCandidates k m (rowSearchIndex p k m)) c) ∧
    (∀ d,m≤2^d → rowAllocatedComparisons p k m≤(2*(m/2+2)+1)*((k/2)*d+k)) := by
  have H (r : ℕ) (hr : r<k/2) : rowBlockCross p k m r (rowSearchIndex p k m r) :=
    rowBlock_search_correct hk hm hp (by omega)
  have hhalf := rowCandidates_half (fun r hr=>(H r hr).2.1)
  have hpos := rowCandidates_positive hk hm hp H
  have hcover (a : ℕ) (ha : 2*a≤k*m) := rowCandidates_cover hk hm hp H ha
  exact ⟨H,shoreCandidates_card _ _ _,nativeShoreArgmax_of_cover (by omega) hp hhalf hpos hcover,
    fun d hd=>rowAllocatedComparisons_bound p k m d hd⟩

#print axioms nativeShoreArgmax_of_cover
#print axioms nativeShoreArgmax_graph
#print axioms rowCandidates_cover
#print axioms rowLowValues_length_bound
#print axioms rowAllocatedComparisons_bound
#print axioms all_exponent_shore_argmax

end
end SparsePartition.RealPower
