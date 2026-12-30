import ProfileRowMinimum
namespace SparsePartition.RealPower
noncomputable section

/-- Delete a known number of zero-cost full slots from the old row
predicate, not from an arbitrary constrained optimizer. -/
lemma rowOK_full_shift {k m r b z d e : ℕ} (hm : 0<m)
    (hr : r<k) (hb : b<m) :
    rowOK k m (r*m+b) z d e ↔ rowOK (k-r) m b z d e := by
  have hdiv : (r*m+b)/m=r := div_exact hm hb rfl
  unfold rowOK
  simp only [hdiv,Nat.div_eq_of_lt hb,Nat.sub_zero,Nat.zero_mul,zero_add]
  constructor
  · rintro ⟨_,hz,hd,he,hzero,hpos,hMass,hres⟩
    exact ⟨by omega,hz,hd,he,hzero,hpos,by omega,hres⟩
  · rintro ⟨_,hz,hd,he,hzero,hpos,hMass,hres⟩
    exact ⟨hr,hz,hd,he,hzero,hpos,by omega,hres⟩

lemma rowCost_full_shift (p : ℝ) {k m r b z d e : ℕ}
    (hm : 0<m) (hb : b<m) :
    rowCost p k m (r*m+b) z d e=rowCost p (k-r) m b z d e := by
  have hdiv : (r*m+b)/m=r := div_exact hm hb rfl
  unfold rowCost
  rw [hdiv,Nat.div_eq_of_lt hb,Nat.sub_zero]

theorem lowCandidate_full_shift {p c : ℝ} {k m r b : ℕ}
    (hm : 0<m) (hr : r<k) (hb : b<m) :
    lowCandidate p k m (r*m+b) c ↔ lowCandidate p (k-r) m b c := by
  have hmul := Nat.mul_le_mul_right m (show r+1≤k by omega)
  rw [Nat.add_mul,Nat.one_mul] at hmul
  have hpure : r*m+b≠k*m := by omega
  have hMul := Nat.mul_le_mul_right m (show 1≤k-r by omega)
  rw [Nat.one_mul] at hMul
  have hpure' : b≠(k-r)*m := by omega
  simp only [lowCandidate,hpure,hpure',false_and,false_or]
  constructor
  · rintro ⟨z,d,e,H,hc⟩
    exact ⟨z,d,e,(rowOK_full_shift hm hr hb).mp H, hc.trans (rowCost_full_shift p hm hb)⟩
  · rintro ⟨z,d,e,H,hc⟩
    exact ⟨z,d,e,(rowOK_full_shift hm hr hb).mpr H,hc.trans (rowCost_full_shift p hm hb).symm⟩

/-- One remaining slot, residual strictly below m: either the exact
singleton low candidate or no low candidate at all. -/
lemma lowCandidate_single_residual {p c : ℝ} {m b : ℕ}
    (hp : 1≤p) (hb : b<m) :
    lowCandidate p 1 m b c ↔ 2*b≤m ∧ c=F m p b := by
  have hdiv : b/m=0 := Nat.div_eq_of_lt hb
  constructor
  · rintro (⟨H,_⟩|⟨z,d,e,H,hc⟩)
    · simp at H; omega
    · unfold rowOK at H
      simp only [hdiv,Nat.sub_zero,Nat.zero_mul,zero_add,Nat.sub_self] at H
      obtain ⟨_,hz,_,_,hzero,_,hmass,_⟩ := H
      obtain ⟨hd,he⟩ := hzero True.intro
      have hzB : z=b := by rw [he] at hmass; omega
      rw [hc,hzB,hd,he]
      constructor
      · omega
      · simp [rowCost,hdiv]
  · rintro ⟨h,hc⟩
    refine Or.inr ⟨b,0,0,?_,?_⟩
    · simp [rowOK,hdiv,h,hb]
    · simpa [rowCost,hdiv] using hc

def rowBlockA (p : ℝ) (k m r b : ℕ) : ℝ :=
  rowLowMin p (k-r) m b
def rowBlockD (p : ℝ) (k m r b : ℕ) : ℝ :=
  if r=0 then F m p b else rowLowMin p (r+1) m (m-b)

/-- True original minimum, not just a numerical score between a pair of
hypothetical relaxed models. Both pure block endpoints are native zero. -/
theorem rowBlock_value {p : ℝ} {k m r b : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k) (hb : b≤m) :
    minimumValue p k m (r*m+b)=
      some (min (rowBlockA p k m r b) (rowBlockD p k m r b)) := by
  have hm0 : 0<m := by omega
  have hs : 2≤k-r := by omega
  by_cases he : b=0
  · subst b
    rw [Nat.add_zero,(pure_quota_no_cutoff hm0 hp (by omega : r≤k)).1]
    unfold rowBlockA rowBlockD
    rw [rowLowMin_zero hm hs hp]
    split_ifs with h
    · simp [zero_cost hp]
    · rw [min_eq_left (rowLowMin_nonneg hm (by omega : 2≤r+1) hp (Nat.sub_le _ _))]
  by_cases he' : b=m
  · subst b
    rw [show r*m+m=(r+1)*m by ring,
      (pure_quota_no_cutoff hm0 hp (by omega : r+1≤k)).1]
    unfold rowBlockA rowBlockD
    split_ifs with h
    · rw [full_cost m hp,min_eq_right (rowLowMin_nonneg hm hs hp le_rfl)]
    · rw [Nat.sub_self,rowLowMin_zero hm (by omega : 2≤r+1) hp,
        min_eq_right (rowLowMin_nonneg hm hs hp le_rfl)]
  have hbm : b<m := by omega
  have hb0 : 0<b := by omega
  let a:=r*m+b
  have hL := rowLowMin_spec (p:=p) hm hs hbm
  have hshift : ∀ c,lowCandidate p k m a c ↔ lowCandidate p (k-r) m b c :=
    fun _ => lowCandidate_full_shift hm0 (by omega) hbm
  have hcomp : k*m-a=(k-r-1)*m+(m-b) := by
    have h : k*m=(r+1+(k-r-1))*m := by congr 1; omega
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at h
    dsimp [a]; omega
  have hcm : m-b<m := by omega
  have hshift' : ∀ c,lowCandidate p k m (k*m-a) c ↔
      lowCandidate p (r+1) m (m-b) c := by
    intro c
    rw [hcomp,lowCandidate_full_shift hm0 (by omega : k-r-1<k) hcm,
      show k-(k-r-1)=r+1 by omega]
  have ha : a≤k*m := by
    have H := Nat.mul_le_mul_right m (show r+1≤k by omega)
    rw [Nat.add_mul,Nat.one_mul] at H
    dsimp [a]; omega
  change minimumValue p k m a=_
  rw [minimumValue,if_pos ha]
  apply List.min?_eq_some_iff.mpr
  by_cases hR : r=0
  · subst r
    simp only [rowBlockA,rowBlockD,Nat.sub_zero,ite_true]
    simp only [Nat.sub_zero] at hL hshift
    have hf : F m p (m-b:ℕ)=F m p b := by rw [Nat.cast_sub hb,symmetry]
    have hsC : ∀ c,lowCandidate p k m (k*m-a) c ↔ 2*(m-b)≤m ∧ c=F m p b := by
      intro c
      have HH := hshift' c
      change lowCandidate p k m (k*m-a) c ↔ lowCandidate p 1 m (m-b) c at HH
      rw [HH,lowCandidate_single_residual hp hcm,hf]
    constructor
    · apply values_iff.mpr
      rcases le_total (rowLowMin p k m b) (F m p b) with h|h
      · rw [min_eq_left h]
        exact Or.inl ((hshift _).mpr (lowValues_iff.mp hL.1))
      · by_cases hhi : 2*(m-b)≤m
        · rw [min_eq_right h]
          exact Or.inr ((hsC _).mpr ⟨hhi,rfl⟩)
        · have H := rowLowMin_single_bound (s:=k) hm (by omega) hp (by omega : 2*b≤m)
          rw [min_eq_left H]
          exact Or.inl ((hshift _).mpr (lowValues_iff.mp hL.1))
    · intro c hc
      rcases values_iff.mp hc with H|H
      · exact (min_le_left _ _).trans (hL.2 _ (lowValues_iff.mpr ((hshift c).mp H)))
      · rw [((hsC c).mp H).2]
        exact min_le_right _ _
  · simp only [rowBlockA,rowBlockD,if_neg hR]
    have hQ := rowLowMin_spec (p:=p) hm (by omega : 2≤r+1) hcm
    constructor
    · apply values_iff.mpr
      rcases le_total (rowLowMin p (k-r) m b) (rowLowMin p (r+1) m (m-b)) with h|h
      · rw [min_eq_left h]
        exact Or.inl ((hshift _).mpr (lowValues_iff.mp hL.1))
      · rw [min_eq_right h]
        exact Or.inr ((hshift' _).mpr (lowValues_iff.mp hQ.1))
    · intro c hc
      rcases values_iff.mp hc with H|H
      · exact (min_le_left _ _).trans (hL.2 _ (lowValues_iff.mpr ((hshift c).mp H)))
      · exact (min_le_right _ _).trans (hQ.2 _ (lowValues_iff.mpr ((hshift' c).mp H)))

lemma rowBlock_A_mono {p : ℝ} {k m r a b : ℕ} (hm : 2≤m)
    (hp : 1≤p) (hr : r+2≤k) (hab : a≤b) (hb : b≤m) :
    rowBlockA p k m r a≤rowBlockA p k m r b :=
  rowLowMin_weak hm (by omega) hp hab hb

lemma rowBlock_D_anti {p : ℝ} {k m r a b : ℕ} (hm : 2≤m)
    (hp : 1≤p) (hlo : shoreBlockLo m r≤a) (hab : a≤b) (hb : b≤m) :
    rowBlockD p k m r b≤rowBlockD p k m r a := by
  unfold rowBlockD
  split_ifs with h
  · simp [shoreBlockLo,h] at hlo
    exact after_center_antitone hp hlo hab hb
  · exact rowLowMin_weak hm (by omega : 2≤r+1) hp (by omega) (by omega)

lemma rowBlock_bracket {p : ℝ} {k m r : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k) :
    shoreBlockLo m r<m ∧
      rowBlockA p k m r (shoreBlockLo m r)≤rowBlockD p k m r (shoreBlockLo m r) ∧
      rowBlockD p k m r m<rowBlockA p k m r m := by
  have hend := rowLowMin_end_positive (p:=p) hm (by omega : 2≤k-r) hp
  by_cases h : r=0
  · subst r
    simp only [shoreBlockLo,rowBlockA,rowBlockD,Nat.sub_zero,ite_true]
    refine ⟨by omega,rowLowMin_single_bound hm (by omega : 2≤k) hp (by omega),?_⟩
    rw [full_cost m hp]
    simpa using hend
  · simp only [shoreBlockLo,rowBlockA,rowBlockD,if_neg h,Nat.sub_self,Nat.sub_zero,
      rowLowMin_zero hm (by omega : 2≤k-r) hp,rowLowMin_zero hm (by omega : 2≤r+1) hp]
    exact ⟨by omega,rowLowMin_nonneg hm (by omega : 2≤r+1) hp le_rfl,hend⟩

def rowBlockCross (p : ℝ) (k m r j : ℕ) : Prop :=
    shoreBlockLo m r≤j ∧ j<m ∧
    rowBlockA p k m r j≤rowBlockD p k m r j ∧
    rowBlockD p k m r (j+1)<rowBlockA p k m r (j+1) ∧
    ∀ b,shoreBlockLo m r≤b→b≤m→
      (rowBlockA p k m r b≤rowBlockD p k m r b ↔ b≤j)

theorem rowBlock_cross_of_adjacent {p : ℝ} {k m r j : ℕ}
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k)
    (hl : shoreBlockLo m r≤j) (hj : j<m)
    (hA : rowBlockA p k m r j≤rowBlockD p k m r j)
    (hD : rowBlockD p k m r (j+1)<rowBlockA p k m r (j+1)) :
    rowBlockCross p k m r j := by
  refine ⟨hl,hj,hA,hD,?_⟩
  intro b hbL hb
  constructor
  · intro H
    by_contra! h
    have h1 := rowBlock_A_mono (p:=p) (k:=k) (r:=r) hm hp hr (show j+1≤b by omega) hb
    have h2 := rowBlock_D_anti (p:=p) (k:=k) (r:=r) hm hp (show shoreBlockLo m r≤j+1 by omega) (show j+1≤b by omega) hb
    exact hD.not_ge (h1.trans (H.trans h2))
  · intro H
    have h1 := rowBlock_A_mono (p:=p) (k:=k) (r:=r) hm hp hr H hj.le
    have h2 := rowBlock_D_anti (p:=p) (k:=k) (r:=r) hm hp hbL H hj.le
    exact (h1.trans hA).trans h2

def rowBlockPred (p : ℝ) (k m r b : ℕ) : Bool :=
  by classical exact decide (rowBlockA p k m r b≤rowBlockD p k m r b)
def rowBlockSearch (p : ℝ) (k m r : ℕ) : ℕ×ℕ :=
  bracketSearch (rowBlockPred p k m r) (shoreBlockLo m r) m

lemma rowBlockPred_true (p : ℝ) (k m r b : ℕ) :
    rowBlockPred p k m r b=true ↔ rowBlockA p k m r b≤rowBlockD p k m r b := by
  classical
  simp [rowBlockPred]

theorem rowBlock_search_correct {p : ℝ} {k m r : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k) :
    rowBlockCross p k m r (rowBlockSearch p k m r).1 := by
  obtain ⟨hlo,hL,hU⟩ := rowBlock_bracket (p:=p) hk hm hp hr
  have hl := (rowBlockPred_true p k m r _).mpr hL
  have hu : rowBlockPred p k m r m=false := by
    cases h : rowBlockPred p k m r m with
    | false => rfl
    | true => exact False.elim ((not_le_of_gt hU) ((rowBlockPred_true p k m r m).mp h))
  have HH := bracketSearch_spec (rowBlockPred p k m r) (shoreBlockLo m r) m hlo hl hu
  change shoreBlockLo m r≤(rowBlockSearch p k m r).1 ∧
    (rowBlockSearch p k m r).1<m ∧
    rowBlockPred p k m r (rowBlockSearch p k m r).1=true ∧
    rowBlockPred p k m r ((rowBlockSearch p k m r).1+1)=false at HH
  refine rowBlock_cross_of_adjacent hm hp hr HH.1 HH.2.1
    ((rowBlockPred_true p k m r _).mp HH.2.2.1) ?_
  by_contra! H
  have he := (rowBlockPred_true p k m r _).mpr H
  rw [HH.2.2.2] at he
  contradiction

theorem rowBlock_search_steps (p : ℝ) (k m r d : ℕ) (h : m≤2^d) :
    (rowBlockSearch p k m r).2≤d :=
  bracketSearch_steps _ _ _ _ ((Nat.sub_le m (shoreBlockLo m r)).trans h)

/-- Reuse the accepted generic crossing-localization lemma. -/
theorem rowBlock_local {p : ℝ} {k m r j b : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k)
    (hc : rowBlockCross p k m r j) (hb : b≤m) :
    let M := fun a=> (minimumValue p k m a).getD 0
    M (r*m+b)≤max (M (r*m+j)) (M (r*m+(j+1))) ∧
    (M (r*m+b)=max (M (r*m+j)) (M (r*m+(j+1))) →
      b=j ∨ b=j+1) := by
  obtain ⟨hl,hj,hA,hD,_⟩ := hc
  have hleft (h : b<j) : rowBlockA p k m r b<rowBlockA p k m r j :=
    rowLowMin_strict hm (by omega : 2≤k-r) hp b j h hj
  have hright (h : j+1<b) : rowBlockD p k m r b<rowBlockD p k m r (j+1) := by
    unfold rowBlockD
    split_ifs with hR
    · simp [shoreBlockLo,hR] at hl
      exact general_argmax_high_strict hp (by omega) h hb
    · exact rowLowMin_strict hm (by omega : 2≤r+1) hp (m-b) (m-(j+1))
        (by omega) (by omega)
  have H := allShore_cross_local hA hD.le hleft hright
  dsimp only
  rw [rowBlock_value hk hm hp hr hb,rowBlock_value hk hm hp hr hj.le,
    rowBlock_value hk hm hp hr (by omega : j+1≤m)]
  simpa only [Option.getD_some,min_eq_left hA,min_eq_right hD.le] using H

#print axioms lowCandidate_full_shift
#print axioms lowCandidate_single_residual
#print axioms rowBlock_value
#print axioms rowBlock_search_correct
#print axioms rowBlock_search_steps
#print axioms rowBlock_local
end
end SparsePartition.RealPower
