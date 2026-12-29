import ProfileAllShoreBlock
import ProfileRealPowerExtremizers
open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

def shoreCandidateBase (k m : ℕ) (j : ℕ→ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (k/2) × Bool)).image
    (fun q=>q.1.val*m+(j q.1.val+if q.2 then 1 else 0))

def shoreCandidates (k m : ℕ) (j : ℕ→ℕ) : Finset ℕ :=
  shoreCandidateBase k m j ∪
    (if k%2=1 then {k/2*m+m/2} else ∅)

lemma shoreCandidate_pair {k m r : ℕ} (j : ℕ→ℕ) (hr : r<k/2) :
    r*m+j r∈shoreCandidates k m j ∧
    r*m+(j r+1)∈shoreCandidates k m j := by
  classical
  unfold shoreCandidates shoreCandidateBase
  constructor
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨(⟨r,hr⟩,false),Finset.mem_univ _,by simp⟩))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨(⟨r,hr⟩,true),Finset.mem_univ _,by simp⟩))

lemma shoreCandidate_center {k m : ℕ} (j : ℕ→ℕ) (h : k%2=1) :
    k/2*m+m/2∈shoreCandidates k m j := by
  unfold shoreCandidates
  rw [if_pos h]
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))

lemma shoreCandidates_card (k m : ℕ) (j : ℕ→ℕ) :
    (shoreCandidates k m j).card≤k := by
  classical
  have hB : (shoreCandidateBase k m j).card≤2*(k/2) := by
    unfold shoreCandidateBase
    calc
      _ ≤ (Finset.univ : Finset (Fin (k/2) × Bool)).card := Finset.card_image_le
      _ = _ := by simp [Fintype.card_prod,Nat.mul_comm]
  have H := Finset.card_union_le (shoreCandidateBase k m j)
    (if k%2=1 then ({k/2*m+m/2}:Finset ℕ) else ∅)
  change (shoreCandidates k m j).card≤_ at H
  by_cases h : k%2=1
  · simp [h] at H; omega
  · simp [h] at H; omega

lemma shoreCandidates_nonempty {k m : ℕ} (hk : 3≤k) (j : ℕ→ℕ) :
    (shoreCandidates k m j).Nonempty := by
  exact ⟨0*m+j 0,(shoreCandidate_pair j (by omega : 0<k/2)).1⟩

private lemma shoreBlock_half_bound {k m r b : ℕ} (hr : r<k/2)
    (hb : b≤m) : 2*(r*m+b)≤k*m := by
  have h : r*m+b≤(r+1)*m := by rw [Nat.add_mul,Nat.one_mul]; omega
  calc
    _ ≤ 2*((r+1)*m) := Nat.mul_le_mul_left 2 h
    _ = (2*(r+1))*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right m (by omega)

private lemma shoreCenter_half_bound {k m : ℕ} (h : k%2=1) :
    2*(k/2*m+m/2)≤k*m := by
  have hk : (2*(k/2)+1)*m=k*m := by congr 1; omega
  calc
    _ = (2*(k/2))*m+2*(m/2) := by ring
    _ ≤ (2*(k/2))*m+m := Nat.add_le_add_left (by omega) _
    _ = (2*(k/2)+1)*m := by ring
    _ = _ := hk

lemma shoreCandidates_half {p : ℝ} {k m : ℕ} {j : ℕ→ℕ}
    (hc : ∀ r<k/2,shoreBlockCross p k m r (j r)) :
    ∀ a∈shoreCandidates k m j,2*a≤k*m := by
  classical
  intro a ha
  unfold shoreCandidates at ha
  rcases Finset.mem_union.mp ha with hB|hC
  · change a∈shoreCandidateBase k m j at hB
    unfold shoreCandidateBase at hB
    obtain ⟨⟨r,q⟩,_,rfl⟩ := Finset.mem_image.mp hB
    have hj := (hc r.val r.isLt).2.1
    apply shoreBlock_half_bound r.isLt
    cases q <;> simp <;> omega
  · by_cases h : k%2=1
    · rw [if_pos h,Finset.mem_singleton] at hC
      rw [hC]; exact shoreCenter_half_bound h
    · simp [h] at hC

/-- Explicit true block candidate dominance, including equality forcing
membership; a tie between the adjacent candidates is never discarded. -/
theorem shoreBlock_candidate_covers {p : ℝ} {k m r b : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p) (hr : r<k/2)
    (hc : shoreBlockCross p k m r (j r)) (hb : b≤m) :
    ∃ c∈shoreCandidates k m j,
      allShoreScore p k m (r*m+b)≤allShoreScore p k m c ∧
      (allShoreScore p k m (r*m+b)=allShoreScore p k m c →
        r*m+b∈shoreCandidates k m j) := by
  have H := shoreBlock_local hk hm hp (by omega : r+2≤k) hc hb
  have hP := shoreCandidate_pair (m:=m) j hr
  rcases le_total (allShoreScore p k m (r*m+j r))
      (allShoreScore p k m (r*m+(j r+1))) with h|h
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

lemma shoreScore_one {p : ℝ} {k m : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : (5:ℝ)/2≤p) :
    allShoreScore p k m 1=F m p 1 := by
  have H := shoreBlock_value (r:=0) (b:=1) hk hm hp (by omega) (by omega)
  simpa [shoreBlockA,shoreBlockD,allShore_B_one (by linarith : 1≤p) (by omega : 2≤k)] using H

lemma shoreCandidates_positive {p : ℝ} {k m : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p)
    (hc : ∀ r<k/2,shoreBlockCross p k m r (j r)) :
    ∃ c∈shoreCandidates k m j,0<allShoreScore p k m c := by
  obtain ⟨c,hc',hbound,_⟩ := shoreBlock_candidate_covers (r:=0) (b:=1)
    hk hm hp (by omega : 0<k/2) (hc 0 (by omega)) (by omega : 1≤m)
  simp only [Nat.zero_mul,zero_add] at hbound
  rw [shoreScore_one hk hm hp] at hbound
  have hF : 0<F m p 1 := by
    unfold F g
    have H : (2:ℝ)≤m := by exact_mod_cast hm
    exact Real.rpow_pos_of_pos (by nlinarith) _
  exact ⟨c,hc',hF.trans_le hbound⟩

/-- Odd number of parts: the central block has equal capacities, hence
the smaller half of its residual is increasing to one unique shore. -/
theorem shoreCenter_value {p : ℝ} {k m b : ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p) (ho : k%2=1)
    (hb : b≤m/2) :
    allShoreScore p k m (k/2*m+b)=generalBalancedScore p m (k/2+1) b := by
  have H := shoreBlock_value (r:=k/2) (b:=b) hk hm hp (by omega) (by omega)
  unfold shoreBlockA shoreBlockD at H
  rw [if_neg (by omega : k/2≠0),show k-k/2=k/2+1 by omega] at H
  have hB := allShore_balanced_weak hm (by linarith : 1≤p) (by omega : 2≤k/2+1)
    b (m-b) (by omega) (by omega)
  rwa [min_eq_left hB] at H

lemma shoreScore_div_le_half {k m a : ℕ} (hm : 0<m)
    (ha : 2*a≤k*m) : a/m≤k/2 := by
  have h := Nat.mod_add_div a m
  by_contra! hh
  have H := Nat.mul_lt_mul_of_pos_right (show k<2*(a/m) by omega) hm
  rw [Nat.mul_assoc,Nat.mul_comm (a/m) m] at H
  omega

/-- Coverage of ALL smaller shores, not just a global attaining witness. -/
theorem shoreCandidates_cover {p : ℝ} {k m a : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p)
    (hc : ∀ r<k/2,shoreBlockCross p k m r (j r))
    (ha : 2*a≤k*m) :
    ∃ c∈shoreCandidates k m j,allShoreScore p k m a≤allShoreScore p k m c ∧
      (allShoreScore p k m a=allShoreScore p k m c → a∈shoreCandidates k m j) := by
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
  · obtain ⟨c,hmC,hv,he⟩ := shoreBlock_candidate_covers hk hm hp hR (hc r hR) hb.le
    rw [←hmass] at hv he
    exact ⟨c,hmC,hv,he⟩
  · have hkm : k*m=(2*(k/2))*m+(k%2)*m := by
      rw [←Nat.add_mul]; congr 1; omega
    have h2a : 2*a=(2*(k/2))*m+2*b := by rw [hmass,hR]; ring
    have h2b : 2*b≤(k%2)*m := by rw [h2a,hkm] at ha; omega
    by_cases ho : k%2=1
    · have hbh : b≤m/2 := by rw [ho,Nat.one_mul] at h2b; omega
      let c:=k/2*m+m/2
      have hv := shoreCenter_value hk hm hp ho hbh
      have hmass' : a=k/2*m+b := by simpa [hR] using hmass
      rw [←hmass'] at hv
      have hcV := shoreCenter_value (b:=m/2) hk hm hp ho le_rfl
      change allShoreScore p k m c=_ at hcV
      refine ⟨c,shoreCandidate_center j ho,?_,?_⟩
      · rw [hv,hcV]
        exact allShore_balanced_weak hm (by linarith : 1≤p) (by omega : 2≤k/2+1)
          b (m/2) hbh (by omega)
      · intro he
        have heq : b=m/2 := by
          by_contra! H
          have hn := allShore_balanced_strict (m:=m) (p:=p)
            (by linarith : 1≤p) (by omega : 2≤k/2+1) b (m/2) (by omega) (by omega)
          rw [hv,hcV] at he
          exact hn.ne he
        have haC : a=c := by rw [hmass,hR,heq]
        rw [haC]; exact shoreCandidate_center j ho
    · have heven : k%2=0 := by omega
      rw [heven,Nat.zero_mul] at h2b
      have hb0 : b=0 := by omega
      have hA : allShoreScore p k m a=0 := by rw [hmass,hb0,Nat.add_zero,shoreScore_pure]
      obtain ⟨c,hmC,hpos⟩ := shoreCandidates_positive hk hm hp hc
      exact ⟨c,hmC,hA.trans_le hpos.le,fun he=>False.elim (hpos.ne' (he.symm.trans hA))⟩

lemma shoreScore_flip {p : ℝ} {k m a : ℕ} (hk : 3≤k) (hm : 0<m)
    (hp : (5:ℝ)/2≤p) (ha : a≤k*m) :
    allShoreScore p k m a=allShoreScore p k m (k*m-a) := by
  have H := (general_argmax_flip ha).mp (all_shore_quota_five_halves hk hm hp ha).1
  exact Option.some.inj (H.symm.trans (all_shore_quota_five_halves hk hm hp (by omega : k*m-a≤k*m)).1)

lemma shoreScore_smaller {p : ℝ} {k m a : ℕ} (hk : 3≤k) (hm : 0<m)
    (hp : (5:ℝ)/2≤p) (ha : a≤k*m) :
    allShoreScore p k m a=allShoreScore p k m (min a (k*m-a)) := by
  rcases le_total a (k*m-a) with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; exact shoreScore_flip hk hm hp ha

/-- A finite candidate set and its attained maximum, both actual:
only the original native minimum/maximum API is consumed. -/
structure ShoreArgmaxCertificate (p : ℝ) (k m : ℕ) (j : ℕ→ℕ) (c : ℝ) : Prop where
  nonempty : (shoreCandidates k m j).Nonempty
  card_le : (shoreCandidates k m j).card≤k
  half : ∀ a∈shoreCandidates k m j,2*a≤k*m
  attained : ∃ a∈shoreCandidates k m j,allShoreScore p k m a=c
  upper : ∀ a∈shoreCandidates k m j,allShoreScore p k m a≤c
  positive : 0<c
  optimum : maximumValue p k m=some c
  shore_iff : ∀ a≤k*m,
    minimumValue p k m a=some c ↔
      min a (k*m-a)∈shoreCandidates k m j ∧
        allShoreScore p k m (min a (k*m-a))=c

theorem shoreArgmax_from_cross {p : ℝ} {k m : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p)
    (hc : ∀ r<k/2,shoreBlockCross p k m r (j r)) :
    ∃ c,ShoreArgmaxCertificate p k m j c := by
  classical
  let S:=shoreCandidates k m j
  let M:=allShoreScore p k m
  have hne : S.Nonempty := shoreCandidates_nonempty hk j
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S M hne
  let c:=M a
  have hhalf := shoreCandidates_half hc
  have hupper (b : ℕ) (hb : b≤k*m) : M b≤c := by
    let z:=min b (k*m-b)
    have hz : 2*z≤k*m := by dsimp [z]; omega
    obtain ⟨w,hw,hbW,_⟩ := shoreCandidates_cover hk hm hp hc hz
    have hflip := shoreScore_smaller hk (by omega : 0<m) hp hb
    change M b=M z at hflip
    rw [hflip]
    exact hbW.trans (hmax w hw)
  have hpos : 0<c := by
    obtain ⟨w,hw,hW⟩ := shoreCandidates_positive hk hm hp hc
    exact hW.trans_le (hmax w hw)
  have hopt : maximumValue p k m=some c := by
    apply List.max?_eq_some_iff.mpr
    constructor
    · exact List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by have H:=hhalf a ha; omega),
        (all_shore_quota_five_halves hk (by omega) hp (by have H:=hhalf a ha; omega)).1⟩
    · intro d hd
      obtain ⟨b,hb,hbd⟩ := List.mem_filterMap.mp hd
      have hb' : b≤k*m := by have H:=List.mem_range.mp hb; omega
      have he := Option.some.inj (hbd.symm.trans (all_shore_quota_five_halves hk (by omega) hp hb').1)
      rw [he]
      exact hupper b hb'
  refine ⟨c,⟨hne,shoreCandidates_card k m j,hhalf,⟨a,ha,rfl⟩,hmax,hpos,hopt,?_⟩⟩
  intro b hb
  let z:=min b (k*m-b)
  have hz : 2*z≤k*m := by dsimp [z]; omega
  have hflip : M b=M z := shoreScore_smaller hk (by omega) hp hb
  have hmV := (all_shore_quota_five_halves hk (by omega) hp hb).1
  change minimumValue p k m b=some (M b) at hmV
  rw [hmV,hflip]
  simp only [Option.some.injEq]
  constructor
  · intro he
    obtain ⟨w,hw,hzW,htie⟩ := shoreCandidates_cover hk hm hp hc hz
    have hW : M w≤c := hmax w hw
    have hEq : M z=M w := le_antisymm hzW (by rwa [he])
    exact ⟨htie hEq,he⟩
  · exact fun H=>H.2

theorem shoreArgmax_original_graph {p c : ℝ} {k m a : ℕ} {j : ℕ→ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p) (ha : a≤k*m)
    (H : ShoreArgmaxCertificate p k m j c)
    {G : SimpleGraph (Fin a ⊕ Fin (k*m-a))}
    (hG : G≤completeBipartiteGraph (Fin a) (Fin (k*m-a))) :
    (∀ q : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m q →
      c^(1/p:ℝ)≤graphNorm p G q) ↔
      G=completeBipartiteGraph (Fin a) (Fin (k*m-a)) ∧
        min a (k*m-a)∈shoreCandidates k m j ∧
        allShoreScore p k m (min a (k*m-a))=c := by
  rw [bipartite_norm_extremizer_iff (by omega : 0<k) hm (by linarith : 1≤p) ha hG H.optimum,
    H.shore_iff a ha]

/-- Actual counted searches consume the existing generic bisection bound.
The score evaluations over this set number at most k. -/
def shoreSearchIndex (p : ℝ) (k m r : ℕ) : ℕ := (shoreBlockSearch p k m r).1
def shoreSearchTotal (p : ℝ) (k m : ℕ) : ℕ :=
  ∑ r∈Finset.range (k/2),(shoreBlockSearch p k m r).2

theorem shoreSearchTotal_bound (p : ℝ) (k m d : ℕ) (h : m≤2^d) :
    shoreSearchTotal p k m + (shoreCandidates k m (shoreSearchIndex p k m)).card
      ≤ (k/2)*d+k := by
  have H : shoreSearchTotal p k m≤(k/2)*d := by
    unfold shoreSearchTotal
    calc
      _ ≤ ∑ _r∈Finset.range (k/2),d :=
        Finset.sum_le_sum (fun r _=>shoreBlock_search_steps p k m r d h)
      _ = _ := by simp
  exact Nat.add_le_add H (shoreCandidates_card k m (shoreSearchIndex p k m))

/-- A conservative comparison budget also counts one score-minimum
comparison and one maximum-scan comparison per candidate. -/
theorem shoreSearchTotal_comparison_bound (p : ℝ) (k m d : ℕ) (h : m≤2^d) :
    shoreSearchTotal p k m + 2*(shoreCandidates k m (shoreSearchIndex p k m)).card
      ≤ (k/2)*d+2*k := by
  have H := shoreSearchTotal_bound p k m d h
  have HH := shoreCandidates_card k m (shoreSearchIndex p k m)
  omega

/-- Full finite all-k result in exact comparison model. No claim of an
executable exact arbitrary-real comparator. Every maximizing original
bipartite graph is characterized by the preceding graph consumer. -/
theorem all_shore_global_argmax {p : ℝ} {k m : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : (5:ℝ)/2≤p) :
    (∀ r<k/2,shoreBlockCross p k m r (shoreSearchIndex p k m r)) ∧
    (∃ c,ShoreArgmaxCertificate p k m (shoreSearchIndex p k m) c) ∧
    (∀ d,m≤2^d → shoreSearchTotal p k m +
      2*(shoreCandidates k m (shoreSearchIndex p k m)).card≤(k/2)*d+2*k) := by
  have H (r : ℕ) (hr : r<k/2) : shoreBlockCross p k m r (shoreSearchIndex p k m r) :=
    shoreBlock_search_correct hk hm hp (by omega)
  exact ⟨H,shoreArgmax_from_cross hk hm hp H,fun d hd=>shoreSearchTotal_comparison_bound p k m d hd⟩

/-- At unit part size the existing zero theorem applies to every
subgraph, not only complete graphs, so there is no completeness claim. -/
theorem shoreArgmax_unit_m {p : ℝ} {k a : ℕ} (hp : (5:ℝ)/2≤p)
    {G : SimpleGraph (Fin a ⊕ Fin (k*1-a))}
    (hG : G≤completeBipartiteGraph (Fin a) (Fin (k*1-a))) :
    maximumValue p k 1=some 0 ∧
      ∀ q : Fin a ⊕ Fin (k*1-a)→Fin k,balanced 1 q → graphCost p G q=0 := by
  have hp1 : 1≤p := by linarith
  exact ⟨singleton_parts_maximum_zero hp1,fun q hq=>singleton_parts_cost_zero hp1 hG q hq⟩

#print axioms shoreCandidates_card
#print axioms shoreCandidates_half
#print axioms shoreCandidates_cover
#print axioms shoreArgmax_from_cross
#print axioms shoreArgmax_original_graph
#print axioms shoreSearchTotal_bound
#print axioms shoreSearchTotal_comparison_bound
#print axioms all_shore_global_argmax
#print axioms shoreArgmax_unit_m
end
end SparsePartition.RealPower
