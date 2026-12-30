import ProfileCutDefectScalar
import ProfileCutDefectOrbit

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section

/-- Actual arbitrary native simple graph: count missing cross pairs D and
actual unordered same-shore edges E. An orbit of a*b shifts of any
balanced assignment suffices. No bipartite premise on G. -/
theorem finite_cut_defect_bound {a b k m : ℕ} {p : ℝ} (hp : 1≤p)
    (ha : 0<a) (hb : 0<b) (G : SimpleGraph (Fin a ⊕ Fin b))
    (q : Fin a ⊕ Fin b→Fin k) (hq : balanced m q) :
    ∃ s : Fin a×Fin b,balanced m (cutRotate q s) ∧
      graphCost p G (cutRotate q s)≤
        (1-(cutMissingPairs G).card/((a:ℝ)*(b:ℝ)))*
          graphCost p (completeBipartiteGraph (Fin a) (Fin b)) q+
        p*(m.choose 2:ℝ)^(p-1)*
          (G\completeBipartiteGraph (Fin a) (Fin b)).edgeSet.ncard := by
  classical
  letI : NeZero a:=⟨ha.ne'⟩
  letI : NeZero b:=⟨hb.ne'⟩
  letI : Nonempty (Fin a×Fin b):=⟨(⟨0,ha⟩,⟨0,hb⟩)⟩
  let K:=completeBipartiteGraph (Fin a) (Fin b)
  let Q (i : Fin k) : ℝ:=((leftCount q i*rightCount q i : ℕ):ℝ)
  let Z (s : Fin a×Fin b) (i : Fin k) : ℝ:=cutMissingPart G (cutRotate q s) i
  let H (s : Fin a×Fin b) (i : Fin k) : ℝ:=partEdges (G\K) (cutRotate q s) i
  let P (s : Fin a×Fin b) (i : Fin k) : ℝ:=partEdges G (cutRotate q s) i
  let D : ℝ:=(cutMissingPairs G).card
  let E : ℝ:=(G\K).edgeSet.ncard
  let L : ℝ:=m.choose 2
  have hQ (i) : 0≤Q i:=by positivity
  have hZ (s i) : 0≤Z s i ∧ Z s i≤Q i := by
    constructor
    · positivity
    · have h:=cutMissing_part_le G (cutRotate q s) i
      rw [cutRotate_left,cutRotate_right] at h
      dsimp [Z,Q]
      exact_mod_cast h
  have hH (s i) : 0≤H s i:=by positivity
  have hP (s i) : P s i=Q i-Z s i+H s i := by
    have h:=cutPart_edge_balance G K (cutRotate q s) i
    have hmiss:=cutMissing_part_native G (cutRotate q s) i
    change partEdges (K\G) (cutRotate q s) i=cutMissingPart G (cutRotate q s) i at hmiss
    rw [hmiss] at h
    have hc:=cutRotate_complete q s i
    change partEdges K (cutRotate q s) i=partEdges K q i at hc
    rw [hc,complete_part_edges] at h
    have h' : P s i+Z s i=Q i+H s i := by
      dsimp [P,Z,Q,H]
      exact_mod_cast h
    linarith
  have hCap (s i) : P s i≤L := by
    dsimp [P,L]
    exact_mod_cast cutPart_choose_bound G (cutRotate q s) (cutRotate_balanced q s hq) i
  have hE (s) : (∑ i,H s i)≤E:=by
    dsimp [H,E]
    exact_mod_cast cutPart_sum_le_edges (G\K) (cutRotate q s)
  have hCount (i) : ∑ s,Z s i=D*Q i := by
    dsimp [Z,D,Q]
    exact_mod_cast cutRotate_missing_sum G q i
  obtain ⟨s,hs⟩:=cutDefect_finite_orbit hp (show 0≤L by positivity)
    Q Z H P hQ hZ hH hP hCap hE hCount
  refine ⟨s,cutRotate_balanced q s hq,?_⟩
  have hC : (∑ i,(Q i)^p)=graphCost p K q:=by
    simp only [Q,graphCost,K,complete_part_edges]
  rw [hC] at hs
  simpa [P,D,E,L,K,graphCost,Fintype.card_prod,Nat.cast_mul] using hs

lemma cutDefect_ratio_le_one {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (G : SimpleGraph (Fin a ⊕ Fin b)) :
    (cutMissingPairs G).card/((a:ℝ)*(b:ℝ))≤1 := by
  have h:=cutMissing_card_bound G
  have hab : 0<(a:ℝ)*(b:ℝ):=mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)
  apply (div_le_iff₀ hab).mpr
  simpa using (show ((cutMissingPairs G).card:ℝ)≤(a:ℝ)*(b:ℝ) by
    exact_mod_cast (by simpa using h : (cutMissingPairs G).card≤a*b))

/-- A finite strict exclusion with any upper bound B for the chosen
complete-cut cost. Can consume the exact native global maximum B. -/
theorem finite_cut_defect_strict {a b k m : ℕ} {p B : ℝ} (hp : 1≤p)
    (ha : 0<a) (hb : 0<b) (G : SimpleGraph (Fin a ⊕ Fin b))
    (q : Fin a ⊕ Fin b→Fin k) (hq : balanced m q)
    (hB : graphCost p (completeBipartiteGraph (Fin a) (Fin b)) q≤B)
    (hguard : p*(m.choose 2:ℝ)^(p-1)*
        (G\completeBipartiteGraph (Fin a) (Fin b)).edgeSet.ncard <
        ((cutMissingPairs G).card:ℝ)*B/((a:ℝ)*(b:ℝ))) :
    ∃ q' : Fin a ⊕ Fin b→Fin k,balanced m q' ∧ graphCost p G q'<B ∧
      (graphCost p G q')^(1/p)<B^(1/p) := by
  obtain ⟨s,hs,hbound⟩:=finite_cut_defect_bound hp ha hb G q hq
  let K:=completeBipartiteGraph (Fin a) (Fin b)
  let C:=graphCost p K q
  let f : ℝ:=(cutMissingPairs G).card/((a:ℝ)*(b:ℝ))
  let A : ℝ:=p*(m.choose 2:ℝ)^(p-1)*(G\K).edgeSet.ncard
  have hf : 0≤1-f:=sub_nonneg.mpr (cutDefect_ratio_le_one ha hb G)
  change (graphCost p G (cutRotate q s))≤(1-f)*C+A at hbound
  have hmul := mul_le_mul_of_nonneg_left hB hf
  change (1-f)*C≤(1-f)*B at hmul
  have hg : A<f*B := by convert hguard using 1 <;> dsimp [A,K,f] <;> ring
  have hlt : graphCost p G (cutRotate q s)<B := by nlinarith only [hbound,hmul,hg]
  have hnn : 0≤graphCost p G (cutRotate q s):=by
    unfold graphCost; positivity
  exact ⟨cutRotate q s,hs,hlt,Real.rpow_lt_rpow hnn hlt (by positivity)⟩

/-- Original exact complete-bipartite maximum, used without repeating
its existing finite optimizer or graph reduction. The new graph is not
assumed a subgraph of the complete cut. -/
theorem finite_cut_defect_below_bipartite_max {k m a : ℕ} {p B : ℝ}
    (hm : 2≤m) (hp : 1≤p) (ha : 0<a) (hb : a<k*m)
    (hB : maximumValue p k m=some B)
    (G : SimpleGraph (Fin a ⊕ Fin (k*m-a)))
    (hguard : p*(m.choose 2:ℝ)^(p-1)*
      (G\completeBipartiteGraph (Fin a) (Fin (k*m-a))).edgeSet.ncard <
      ((cutMissingPairs G).card:ℝ)*B/((a:ℝ)*((k*m-a : ℕ):ℝ))) :
    ∃ q' : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q' ∧ graphCost p G q'<B ∧
      (graphCost p G q')^(1/p)<B^(1/p) := by
  obtain ⟨c,hc,⟨q,hq,hcost⟩,_⟩:=native_minimum (by omega : 0<m) hp hb.le
  have hmem : c∈maxValues p k m :=
    List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),hc⟩
  have hm' : (maxValues p k m).max?=some B:=hB
  have hcB := (List.max?_eq_some_iff.mp hm').2 _ hmem
  exact finite_cut_defect_strict hp ha (by omega) G q hq (hcost.trans_le hcB) hguard

#print axioms finite_cut_defect_bound
#print axioms finite_cut_defect_strict
#print axioms finite_cut_defect_below_bipartite_max
end
end SparsePartition.RealPower
