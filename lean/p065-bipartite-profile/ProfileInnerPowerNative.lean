import ProfileInnerPowerThreshold
import ProfileMiddleGlobalQuota
import ProfileRealPowerNorm

namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

/-- Every normalized smaller pair is an actual row candidate. -/
lemma inner_pair_candidate {m b z : ℕ} {p : ℝ} (hb : 0< b)
    (hm : 2*b≤ m) (hz : z≤ b/2) :
    candidate p 3 m (m+b) (innerPair m b p z) := by
  have hm0 : 0< m := by omega
  have hb' : b< m := by omega
  apply Or.inl
  apply (inter_low_pair_row (m:=m) (b:=b) hm0 hb').mp
  refine ⟨z,b-z,by omega,by omega,by omega,?_⟩
  unfold innerPair
  rw [Nat.cast_sub (show z≤ b by omega)]

private lemma inner_pair_reflect {m b x y : ℕ} (hxy : x+y=b) (p : ℝ) :
    ∃ z≤ b/2, innerPair m b p z=F m p x+F m p y := by
  by_cases h : x≤ b/2
  · refine ⟨x,h,?_⟩
    have he : y=b-x := by omega
    simp [innerPair,he,Nat.cast_sub (show x≤ b by omega)]
  · refine ⟨y,by omega,?_⟩
    have he : x=b-y := by omega
    simp [innerPair,he,Nat.cast_sub (show y≤ b by omega),add_comm]

/-- Both orientations are included in the original candidate list.
Do not equate that whole list with smaller pair values: an asymmetric
complement row can cost more. It is dominated by a smaller pair. -/
theorem inner_candidate_dominated {m b : ℕ} {p c : ℝ} (hb : 0< b)
    (hm : 2*b≤ m) (hp : 1≤ p) (hc : candidate p 3 m (m+b) c) :
    ∃ z≤ b/2, innerPair m b p z≤ c := by
  have hm0 : 0< m := by omega
  have hb' : b< m := by omega
  rcases hc with H|H
  · obtain ⟨x,y,hx,hy,hsum,he⟩ := (inter_low_pair_row (m:=m) (b:=b) hm0 hb').mpr H
    obtain ⟨z,hz,HE⟩ := inner_pair_reflect (m:=m) hsum p
    exact ⟨z,hz,(HE.trans he.symm).le⟩
  · rw [show 3*m-(m+b)=m+(m-b) by omega] at H
    obtain ⟨x,y,hx,hy,hsum,he⟩ :=
      (inter_low_pair_row (m:=m) (b:=m-b) hm0 (by omega)).mpr H
    by_cases h : b=m-b
    · obtain ⟨z,hz,HE⟩ := inner_pair_reflect (m:=m) (hsum.trans h.symm) p
      exact ⟨z,hz,(HE.trans he.symm).le⟩
    · obtain ⟨u,v,hu,hv,hs,hlt⟩ := inter_trim_pair hp hx hy (b:=b) (by omega)
      obtain ⟨z,hz,HE⟩ := inner_pair_reflect (m:=m) hs p
      exact ⟨z,hz,(HE.trans_lt (hlt.trans_eq he.symm)).le⟩

/-- Exact original list minimum, with the true smaller-pair staircase. -/
theorem inner_minimum_iff {m b z : ℕ} {p : ℝ} (hb : 0< b)
    (hm : 2*b≤ m) (hp : 1≤ p) (hz : z≤ b/2) :
    minimumValue p 3 m (m+b)=some (innerPair m b p z) ↔
    innerThresholdCondition m b hm p z := by
  have ha : m+b≤3*m := by omega
  have hp0 : 0< p := by linarith
  unfold minimumValue
  rw [if_pos ha,List.min?_eq_some_iff]
  constructor
  · intro H
    apply (innerPair_minimal_iff hm hp0 hz).mp
    intro y hy
    exact H.2 _ (values_iff.mpr (inner_pair_candidate hb hm hy))
  · intro H
    refine ⟨values_iff.mpr (inner_pair_candidate hb hm hz),?_⟩
    intro d hd
    obtain ⟨y,hy,HY⟩ := inner_candidate_dominated hb hm hp (values_iff.mp hd)
    exact ((innerPair_minimal_iff hm hp0 hz).mpr H y hy).trans HY

/-- Native exact graph cost attainment and universal lower bound for
every balanced triple partition of the actual complete inner shore graph. -/
theorem inner_original_cost_iff {m b z : ℕ} {p : ℝ} (hb : 0< b)
    (hm : 2*b≤ m) (hp : 1≤ p) (hz : z≤ b/2) :
    let G := completeBipartiteGraph (Fin (m+b)) (Fin (3*m-(m+b)))
    ((∃ t : Fin (m+b) ⊕ Fin (3*m-(m+b))→Fin 3,
       balanced m t ∧ graphCost p G t=innerPair m b p z) ∧
     ∀ t : Fin (m+b) ⊕ Fin (3*m-(m+b))→Fin 3,
       balanced m t → innerPair m b p z≤ graphCost p G t) ↔
    innerThresholdCondition m b hm p z := by
  obtain ⟨d,hd,⟨q,hq,hqc⟩,hall⟩ := native_minimum (k:=3)
    (m:=m) (a:=m+b) (by omega) hp (by omega)
  have H := inner_minimum_iff hb hm hp hz
  constructor
  · rintro ⟨⟨t,ht,htc⟩,hl⟩
    have hdle := (hall t ht).trans_eq htc
    have hdge := (hl q hq).trans_eq hqc
    have he := le_antisymm hdle hdge
    exact H.mp (hd.trans (congrArg some he))
  · intro he
    have hE := Option.some.inj (hd.symm.trans (H.mpr he))
    rw [hE] at hqc hall
    exact ⟨⟨q,hq,hqc⟩,hall⟩

theorem inner_minimum_balanced {m b : ℕ} {p : ℝ} (hb : 0< b)
    (hm : 2*b≤ m) (hp : 1≤ p) (hP : innerPairCutoff m b≤ p) :
    minimumValue p 3 m (m+b)=some (innerPair m b p (b/2:ℕ)) :=
  (inner_minimum_iff hb hm hp le_rfl).mpr
    ((innerPair_minimal_iff hm (by linarith : 0< p) (le_refl (b/2))).mp
      (inner_balanced_minimal hm (by linarith : 0< p) hP))

/-- Special case b=0 is pure allocation. No fabricated extra row
assumption is needed when the complementary quotient becomes two. -/
theorem inner_pure_minimum {m : ℕ} {p : ℝ} (hm : 0< m) (hp : 1≤ p) :
    minimumValue p 3 m m=some 0 := by
  have ha : m≤3*m := by omega
  have H : candidate p 3 m m 0 := by
    apply Or.inl
    have H' := (inter_low_pair_row (m:=m) (b:=0) (p:=p) (c:=0) hm hm).mp
    simpa using H' ⟨0,0,by omega,by omega,rfl,by simp [zero_cost hp]⟩
  unfold minimumValue
  rw [if_pos ha,List.min?_eq_some_iff]
  refine ⟨values_iff.mpr H,?_⟩
  intro d hd
  obtain ⟨x,hx,he⟩ := candidate_realized hp ha (values_iff.mp hd)
  rw [←he]
  unfold cost
  apply Finset.sum_nonneg
  intro i hi
  unfold F g
  exact Real.rpow_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast hx.1 i))) _

#print axioms inner_pair_candidate
#print axioms inner_candidate_dominated
#print axioms inner_minimum_iff
#print axioms inner_original_cost_iff
#print axioms inner_minimum_balanced
#print axioms inner_pure_minimum
end
end SparsePartition.RealPower
