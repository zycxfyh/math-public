import ProfileCubicOddCert
import ProfileCubicEvenCert

namespace SparsePartition.RealPower

-- Native integer row checker for the single genuinely adverse part size.
-- The original three-part row semantics and integer-to-real cast are reused.
def cube621RowCheck (z : ℕ) : Bool :=
  match rowOf 3 621 384 z with
  | none => true
  | some (u,d,e) => decide (753769761472512≤rowCostNat 3 3 621 384 u d e)

lemma cube621_shard_0 : ∀ i : Fin 16, cube621RowCheck (0+i.val)=true := by decide
lemma cube621_shard_1 : ∀ i : Fin 16, cube621RowCheck (16+i.val)=true := by decide
lemma cube621_shard_2 : ∀ i : Fin 16, cube621RowCheck (32+i.val)=true := by decide
lemma cube621_shard_3 : ∀ i : Fin 16, cube621RowCheck (48+i.val)=true := by decide
lemma cube621_shard_4 : ∀ i : Fin 16, cube621RowCheck (64+i.val)=true := by decide
lemma cube621_shard_5 : ∀ i : Fin 16, cube621RowCheck (80+i.val)=true := by decide
lemma cube621_shard_6 : ∀ i : Fin 16, cube621RowCheck (96+i.val)=true := by decide
lemma cube621_shard_7 : ∀ i : Fin 16, cube621RowCheck (112+i.val)=true := by decide
lemma cube621_shard_8 : ∀ i : Fin 16, cube621RowCheck (128+i.val)=true := by decide
lemma cube621_shard_9 : ∀ i : Fin 16, cube621RowCheck (144+i.val)=true := by decide
lemma cube621_shard_10 : ∀ i : Fin 16, cube621RowCheck (160+i.val)=true := by decide
lemma cube621_shard_11 : ∀ i : Fin 16, cube621RowCheck (176+i.val)=true := by decide
lemma cube621_shard_12 : ∀ i : Fin 16, cube621RowCheck (192+i.val)=true := by decide
lemma cube621_shard_13 : ∀ i : Fin 16, cube621RowCheck (208+i.val)=true := by decide
lemma cube621_shard_14 : ∀ i : Fin 16, cube621RowCheck (224+i.val)=true := by decide
lemma cube621_shard_15 : ∀ i : Fin 16, cube621RowCheck (240+i.val)=true := by decide
lemma cube621_shard_16 : ∀ i : Fin 16, cube621RowCheck (256+i.val)=true := by decide
lemma cube621_shard_17 : ∀ i : Fin 16, cube621RowCheck (272+i.val)=true := by decide
lemma cube621_shard_18 : ∀ i : Fin 16, cube621RowCheck (288+i.val)=true := by decide
lemma cube621_shard_19 : ∀ i : Fin 16, cube621RowCheck (304+i.val)=true := by decide

lemma cube621_rows_all (z : ℕ) (hz : z≤310) : cube621RowCheck z=true := by
  let q:=z/16
  let r : Fin 16:=⟨z%16,Nat.mod_lt _ (by decide)⟩
  have hq : q≤19 := by dsimp [q]; omega
  have he : z=16*q+r.val := by dsimp [q,r]; omega
  have hc : q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8∨q=9∨q=10∨q=11∨q=12∨q=13∨q=14∨q=15∨q=16∨q=17∨q=18∨q=19 := by omega
  rw [he]
  rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact cube621_shard_0 r
  · rw [h]; exact cube621_shard_1 r
  · rw [h]; exact cube621_shard_2 r
  · rw [h]; exact cube621_shard_3 r
  · rw [h]; exact cube621_shard_4 r
  · rw [h]; exact cube621_shard_5 r
  · rw [h]; exact cube621_shard_6 r
  · rw [h]; exact cube621_shard_7 r
  · rw [h]; exact cube621_shard_8 r
  · rw [h]; exact cube621_shard_9 r
  · rw [h]; exact cube621_shard_10 r
  · rw [h]; exact cube621_shard_11 r
  · rw [h]; exact cube621_shard_12 r
  · rw [h]; exact cube621_shard_13 r
  · rw [h]; exact cube621_shard_14 r
  · rw [h]; exact cube621_shard_15 r
  · rw [h]; exact cube621_shard_16 r
  · rw [h]; exact cube621_shard_17 r
  · rw [h]; exact cube621_shard_18 r
  · rw [h]; exact cube621_shard_19 r

theorem cube621_original_minimum :
    minimumValue 3 3 621 384=some (753769761472512:ℝ) := by
  have hm : 0<(621:ℕ) := by decide
  have hS := candidate_single (p:=3) (k:=3) (a:=384) hm (by norm_num : (1:ℝ)≤3) (by decide)
  have hmem : candidate 3 3 621 384 (753769761472512:ℝ) := by
    norm_num [F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hS
    exact hS
  have hall (c : ℝ) (hc : candidate 3 3 621 384 c) : (753769761472512:ℝ)≤c := by
    rcases hc with hc|hc
    · rcases hc with ⟨h,_⟩|⟨z,d,e,h,hc⟩
      · omega
      have hz : z≤310 := by have := h.2.1; omega
      have hh := cube621_rows_all z hz
      unfold cube621RowCheck at hh
      rw [rowOf_complete h] at hh
      have hn : 753769761472512≤rowCostNat 3 3 621 384 z d e := of_decide_eq_true hh
      have hcast : (↑(rowCostNat 3 3 621 384 z d e):ℝ)=rowCost 3 3 621 384 z d e := by
        simpa only [Nat.cast_ofNat] using (rowCostNat_cast (p:=3) hm h)
      rw [hc,←hcast]
      exact_mod_cast hn
    · have he := complement_three_low (p:=3) (m:=621) (a:=384)
        (by norm_num) (by decide) (by decide) (by decide) hc
      rw [he]
      norm_num [F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  simp only [minimumValue,if_pos (show 384≤3*(621:ℕ) by decide)]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmem,fun c hc=>hall c (values_iff.mp hc)⟩

theorem cubic_621_not_central :
    maximumValue 3 3 621≠some (threeCenterCap 3 621) := by
  intro h
  have hmem : (753769761472512:ℝ)∈maxValues 3 3 621 :=
    List.mem_filterMap.mpr ⟨384,List.mem_range.mpr (by decide),cube621_original_minimum⟩
  have hh := (List.max?_eq_some_iff.mp h).2 _ hmem
  norm_num [threeCenterCap,F,g,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hh

theorem cubic_even_exact {m : ℕ} (hm : 2≤m) (he : m%2=0) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  by_cases h : 44≤m
  · exact cubic_even_large h he
  · have hm' : m=2*(m/2) := by omega
    have hs := cubic_even_small (q:=m/2) (by omega) (by omega)
    simpa only [←hm'] using hs

theorem cubic_from622_exact {m : ℕ} (hm : 622≤m) :
    maximumValue 3 3 m=some (threeCenterCap 3 m) := by
  by_cases he : m%2=0
  · exact cubic_even_exact (by omega) he
  by_cases h : 667≤m
  · exact cubic_all_large h
  have hm' : m=623+2*((m-623)/2) := by omega
  have hh := cubic_odd_bridge (q:=((m-623)/2)) (by omega)
  simpa only [←hm'] using hh

-- 622 is the exact uniform onset, not merely a sufficient large-size bound.
theorem cubic_central_tail_iff (N : ℕ) :
    (∀ m≥N, maximumValue 3 3 m=some (threeCenterCap 3 m)) ↔ 622≤N := by
  constructor
  · intro h
    by_contra! hn
    exact cubic_621_not_central (h 621 (by omega))
  · intro h m hm
    exact cubic_from622_exact (h.trans hm)

#print axioms cube621_original_minimum
#print axioms cubic_621_not_central
#print axioms cubic_even_exact
#print axioms cubic_from622_exact
#print axioms cubic_central_tail_iff
end SparsePartition.RealPower
