import ProfileRowArgmax
namespace SparsePartition.RealPower
noncomputable section

/-- Exact integer counterpart uses the old executable row lists, no
new enumerator. The real comparator remains noncomputable in general. -/
def rowLowMinNat (p s m b : ℕ) : ℕ :=
  ((lowValuesNat p s m (min b (m-1))).min?).getD 0

theorem rowLowMinNat_cast (p s m b : ℕ) (hm : 0<m) :
    rowLowMin (p:ℝ) s m b=(rowLowMinNat p s m b:ℝ) := by
  unfold rowLowMin rowLowMinNat
  rw [←lowValuesNat_cast p s m _ hm,min_cast]
  cases h : (lowValuesNat p s m (min b (m-1))).min? <;> simp [h]

private lemma rowLowMin_nat_value {s m b v : ℕ} (hm : 0<m)
    (H : rowLowMinNat 1 s m b=v) :
    rowLowMin 1 s m b=(v:ℝ) := by
  simpa [H] using rowLowMinNat_cast 1 s m b hm

private lemma rowL43 : rowLowMin 1 4 6 3=9 := by
  simpa using rowLowMin_nat_value (s:=4) (m:=6) (b:=3) (v:=9) (by decide) (by decide)
private lemma rowL44 : rowLowMin 1 4 6 4=14 := by
  simpa using rowLowMin_nat_value (s:=4) (m:=6) (b:=4) (v:=14) (by decide) (by decide)
private lemma rowL33 : rowLowMin 1 3 6 3=9 := by
  simpa using rowLowMin_nat_value (s:=3) (m:=6) (b:=3) (v:=9) (by decide) (by decide)
private lemma rowL34 : rowLowMin 1 3 6 4=14 := by
  simpa using rowLowMin_nat_value (s:=3) (m:=6) (b:=4) (v:=14) (by decide) (by decide)
private lemma rowL23 : rowLowMin 1 2 6 3=9 := by
  simpa using rowLowMin_nat_value (s:=2) (m:=6) (b:=3) (v:=9) (by decide) (by decide)
private lemma rowL22 : rowLowMin 1 2 6 2=8 := by
  simpa using rowLowMin_nat_value (s:=2) (m:=6) (b:=2) (v:=8) (by decide) (by decide)

private def lowpJ (_r : ℕ) : ℕ := 3

private lemma lowpJ_cross (r : ℕ) (hr : r<4/2) :
    rowBlockCross 1 4 6 r (lowpJ r) := by
  have H : r=0∨r=1 := by omega
  rcases H with rfl|rfl
  all_goals apply rowBlock_cross_of_adjacent (by decide) (by norm_num) (by decide)
  all_goals norm_num [lowpJ,shoreBlockLo,rowBlockA,rowBlockD,rowL43,rowL44,rowL33,rowL34,
    rowL23,rowL22,F,g]

private lemma lowpJ_candidates :
    shoreCandidates 4 6 lowpJ=({3,4,9,10}:Finset ℕ) := by
  classical
  ext a
  constructor
  · intro ha
    unfold shoreCandidates at ha
    rcases Finset.mem_union.mp ha with hb|hb
    · unfold shoreCandidateBase at hb
      obtain ⟨⟨r,q⟩,_,rfl⟩ := Finset.mem_image.mp hb
      fin_cases r <;> cases q <;> norm_num [lowpJ]
    · norm_num at hb
  · intro ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · simpa [lowpJ] using (shoreCandidate_pair (k:=4) (m:=6) lowpJ (by decide : 0<4/2)).1
    · simpa [lowpJ] using (shoreCandidate_pair (k:=4) (m:=6) lowpJ (by decide : 0<4/2)).2
    · simpa [lowpJ] using (shoreCandidate_pair (k:=4) (m:=6) lowpJ (by decide : 1<4/2)).1
    · simpa [lowpJ] using (shoreCandidate_pair (k:=4) (m:=6) lowpJ (by decide : 1<4/2)).2

private lemma lowpJ_value (a : ℕ) (ha : a∈shoreCandidates 4 6 lowpJ) :
    nativeShoreScore 1 4 6 a≤9 ∧
      (nativeShoreScore 1 4 6 a=9 ↔ a=3∨a=9) := by
  rw [lowpJ_candidates] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  have hNat (a c : ℕ) (H : minimumNat 1 4 6 a=some c) :
      nativeShoreScore 1 4 6 a=(c:ℝ) := by
    unfold nativeShoreScore
    have h := minimumNat_cast 1 4 6 a (by decide)
    rw [H] at h
    simpa using congrArg (fun v : Option ℝ=>v.getD 0) h
  rcases ha with rfl|rfl|rfl|rfl
  · rw [hNat 3 9 (by decide)]; norm_num
  · rw [hNat 4 8 (by decide)]; norm_num
  · rw [hNat 9 9 (by decide)]; norm_num
  · rw [hNat 10 8 (by decide)]; norm_num

/-- At a genuinely low exponent, two different full blocks tie for the
global optimum. This example uses four original scalar scores only. -/
theorem all_exponent_audit_p1_four_six :
    maximumValue 1 4 6=some (9:ℝ) ∧
      ∀ a≤24,minimumValue 1 4 6 a=some (9:ℝ) ↔
        a=3∨a=9∨a=15∨a=21 := by
  obtain ⟨c,H⟩ := nativeShoreArgmax_of_cover (p:=1) (k:=4) (m:=6)
    (S:=shoreCandidates 4 6 lowpJ) (by decide) (by norm_num)
    (rowCandidates_half (fun r hr=>(lowpJ_cross r hr).2.1))
    (rowCandidates_positive (by decide) (by decide) (by norm_num) lowpJ_cross)
    (fun a ha=>rowCandidates_cover (by decide) (by decide) (by norm_num) lowpJ_cross ha)
  have h3 : 3∈shoreCandidates 4 6 lowpJ := by rw [lowpJ_candidates]; simp
  have h9 : 9∈shoreCandidates 4 6 lowpJ := by rw [lowpJ_candidates]; simp
  have hL := H.upper 3 h3
  rw [(lowpJ_value 3 h3).2.mpr (Or.inl rfl)] at hL
  obtain ⟨w,hw,he⟩ := H.attained
  have hU := (lowpJ_value w hw).1
  rw [he] at hU
  have hc : c=9 := le_antisymm hU hL
  rw [hc] at H
  refine ⟨H.optimum,?_⟩
  intro a ha
  have HH := H.shore_iff a (by simpa using ha)
  constructor
  · intro h
    obtain ⟨hz,hval⟩ := HH.mp h
    have ht := (lowpJ_value _ hz).2.mp hval
    change min a (24-a)=3∨min a (24-a)=9 at ht
    omega
  · intro h
    have hy : min a (4*6-a)=3∨min a (4*6-a)=9 := by omega
    rcases hy with h|h
    · exact HH.mpr ⟨by rw [h]; exact h3,by rw [h]; exact (lowpJ_value 3 h3).2.mpr (Or.inl rfl)⟩
    · exact HH.mpr ⟨by rw [h]; exact h9,by rw [h]; exact (lowpJ_value 9 h9).2.mpr (Or.inr rfl)⟩

/-- Negative control: the old row-list minimum is not the minimum over
arbitrary constrained all-low vectors. Never assert that stronger claim. -/
theorem reject_rowLowMin_is_all_constrained :
    rowLowMin 1 4 6 5=19 ∧
      ∃ x : Fin 4→ℕ, feasible 6 5 x ∧ (∀ i,2*x i≤6) ∧ cost 6 1 x<rowLowMin 1 4 6 5 := by
  have h : rowLowMin 1 4 6 5=(19:ℝ) :=
    rowLowMin_nat_value (s:=4) (m:=6) (b:=5) (v:=19) (by decide) (by decide)
  refine ⟨h,![3,2,0,0],?_,?_,?_⟩
  · constructor
    · intro i; fin_cases i <;> decide
    · decide
  · intro i; fin_cases i <;> decide
  · rw [h]
    norm_num [cost,Fin.sum_univ_succ,F,g]

/-- Native pure shore score and artificial row endpoint sentinel differ. -/
theorem reject_row_sentinel_is_native_pure :
    0<rowLowMin 1 2 3 3 ∧ minimumValue 1 2 3 3=some 0 := by
  refine ⟨rowLowMin_end_positive (by decide) (by decide) (by norm_num),?_⟩
  simpa using (pure_quota_no_cutoff (k:=2) (r:=1) (m:=3) (p:=1)
    (by decide) (by norm_num) (by decide)).1

#print axioms all_exponent_shore_argmax
#print axioms nativeShoreArgmax_graph
#print axioms rowLowMinNat_cast
#print axioms all_exponent_audit_p1_four_six
#print axioms reject_rowLowMin_is_all_constrained
#print axioms reject_row_sentinel_is_native_pure
end
end SparsePartition.RealPower
