import ProfileInnerPowerPair

namespace SparsePartition.RealPower
noncomputable section
open Set

lemma innerStep_exponent_negative {m b z : ℕ} {p q : ℝ}
    (hm : 2*b≤ m) (hz : z< b/2) (hp : 0< p) (hpq : p< q)
    (hstep : innerStep m b p z≤0) : innerStep m b q z<0 := by
  let a := g (m:ℝ) z
  let B := g (m:ℝ) ((z:ℝ)+1)
  let c := g (m:ℝ) ((b:ℝ)-z-1)
  let d := g (m:ℝ) ((b:ℝ)-z)
  have hmR : 2*(b:ℝ)≤ m := by exact_mod_cast hm
  have hzR : 2*((z:ℝ)+1)≤ b := by exact_mod_cast (show 2*(z+1)≤ b by omega)
  have hz0 : 0≤(z:ℝ) := by positivity
  have ha : 0≤ a := by dsimp [a,g]; exact mul_nonneg hz0 (by linarith)
  have hab : a< B := g_strict_mono (by linarith : (z:ℝ)< z+1) (by linarith)
  have hbc : B≤ c := g_mono (by linarith : (z:ℝ)+1≤ b-z-1) (by linarith)
  have hcd : c< d := g_strict_mono (by linarith : (b:ℝ)-z-1< b-z) (by linarith)
  have eqstep (r : ℝ) : innerStep m b r z=B^r-a^r+c^r-d^r := by
    unfold innerStep innerPair F
    dsimp [a,B,c,d]
    rw [show (b:ℝ)-(z+1)=b-z-1 by ring]
    ring
  rw [eqstep] at hstep ⊢
  linarith only [middle_ordered_increment ha hab hbc hcd hp hpq (by linarith only [hstep])]

lemma innerStep_continuousOn (m b z : ℕ) :
    ContinuousOn (fun p=>innerStep m b p z) (Icc (1:ℝ) (innerPairCutoff m b)) := by
  have H (x : ℝ) : ContinuousOn (fun p=>F m p x) (Icc (1:ℝ) (innerPairCutoff m b)) := by
    intro p hp
    change ContinuousWithinAt (fun r : ℝ=>g m x ^ r) _ p
    exact (Real.continuousAt_const_rpow' (show p≠0 by linarith [hp.1])).continuousWithinAt
  unfold innerStep innerPair
  exact ((H _).add (H _)).sub ((H _).add (H _))

theorem innerStep_threshold {m b z : ℕ} (hm : 2*b≤ m) (hz : z< b/2) :
    ∃ θ : ℝ, 1<θ ∧ θ< innerPairCutoff m b ∧ innerStep m b θ z=0 ∧
      (∀ p>0, innerStep m b p z≤0 ↔ θ≤ p) ∧
      (∀ p>0, 0≤ innerStep m b p z ↔ p≤θ) := by
  have hb : 0<(b:ℝ) := by exact_mod_cast (show 0< b by omega)
  have hmR : 2*(b:ℝ)≤ m := by exact_mod_cast hm
  have hC : 1< innerPairCutoff m b := (innerCurveCutoff_range (innerPairA_ge hb hmR)).1
  have h1 := innerStep_one_positive (m:=m) hz
  have hH := innerStep_high_negative hm (p:=innerPairCutoff m b) le_rfl hz
  obtain ⟨θ,hθ,he⟩ := (intermediate_value_Icc' hC.le (innerStep_continuousOn m b z))
    (show (0:ℝ)∈Icc (innerStep m b (innerPairCutoff m b) z) (innerStep m b 1 z) from
      ⟨hH.le,h1.le⟩)
  change innerStep m b θ z=0 at he
  have hθ0 : 1<θ := by
    rcases eq_or_lt_of_le hθ.1 with h|h
    · subst θ
      linarith only [he,h1]
    · exact h
  have hθ1 : θ< innerPairCutoff m b := by
    rcases eq_or_lt_of_le hθ.2 with h|h
    · rw [h] at he
      linarith only [he,hH]
    · exact h
  have hθpos : 0<θ := by linarith
  have hlt (p : ℝ) (hp : 0< p) (hpt : p<θ) : 0< innerStep m b p z := by
    by_contra! hn
    have H := innerStep_exponent_negative hm hz hp hpt hn
    linarith only [he,H]
  have hgt (p : ℝ) (htp : θ< p) : innerStep m b p z<0 :=
    innerStep_exponent_negative hm hz hθpos htp he.le
  refine ⟨θ,hθ0,hθ1,he,?_,?_⟩
  · intro p hp
    constructor
    · intro hn
      by_contra! h
      exact (not_lt_of_ge hn) (hlt p hp h)
    · intro hh
      rcases eq_or_lt_of_le hh with h|h
      · rw [←h,he]
      · exact (hgt p h).le
  · intro p hp
    constructor
    · intro hn
      by_contra! h
      exact (not_lt_of_ge hn) (hgt p h)
    · intro hh
      rcases eq_or_lt_of_le hh with h|h
      · rw [h,he]
      · exact (hlt p hp h).le

def innerThreshold (m b : ℕ) (hm : 2*b≤ m) (i : Fin (b/2)) : ℝ :=
  Classical.choose (innerStep_threshold hm i.isLt)

lemma innerThreshold_spec (m b : ℕ) (hm : 2*b≤ m) (i : Fin (b/2)) :
    1< innerThreshold m b hm i ∧ innerThreshold m b hm i< innerPairCutoff m b ∧
    innerStep m b (innerThreshold m b hm i) i=0 ∧
    (∀ p>0, innerStep m b p i≤0 ↔ innerThreshold m b hm i≤ p) ∧
    (∀ p>0, 0≤ innerStep m b p i ↔ p≤ innerThreshold m b hm i) :=
  Classical.choose_spec (innerStep_threshold hm i.isLt)

theorem innerThreshold_strictMono (m b : ℕ) (hm : 2*b≤ m) :
    StrictMono (innerThreshold m b hm) := by
  intro i j hij
  have hi := innerThreshold_spec m b hm i
  have hj := innerThreshold_spec m b hm j
  have H := innerStep_positive_propagates hm hi.1.le (show i.val< j.val from hij)
    j.isLt hi.2.2.1.ge
  by_contra! hn
  have hneg := (hj.2.2.2.1 _ (by linarith [hi.1])).2 hn
  exact (not_lt_of_ge hneg) H

def innerThresholdCondition (m b : ℕ) (hm : 2*b≤ m) (p : ℝ) (z : ℕ) : Prop :=
  (∀ i : Fin (b/2), i.val< z → innerThreshold m b hm i≤ p) ∧
  (∀ i : Fin (b/2), z≤ i.val → p≤ innerThreshold m b hm i)

private lemma inner_chain {f : ℕ→ℝ} {a b : ℕ} (hab : a≤ b)
    (hstep : ∀ i,a≤ i → i< b → f i≤ f (i+1)) : f a≤ f b := by
  induction b generalizing a with
  | zero =>
    have ha : a=0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases hEq : a=b+1
    · rw [hEq]
    · have ha : a≤ b := by omega
      exact (ih ha (fun i hi hj=>hstep i hi (by omega))).trans (hstep b ha (by omega))

theorem innerPair_minimal_iff {m b z : ℕ} {p : ℝ} (hm : 2*b≤ m)
    (hp : 0< p) (hz : z≤ b/2) :
    (∀ y≤ b/2, innerPair m b p z≤ innerPair m b p y) ↔
    innerThresholdCondition m b hm p z := by
  constructor
  · intro hmin
    constructor
    · intro i hi
      let j : Fin (b/2) := ⟨z-1,by omega⟩
      have hj : innerPair m b p z≤ innerPair m b p (z-1:ℕ) :=
        hmin _ (by omega)
      have hcast : ((z-1:ℕ):ℝ)+1=z := by exact_mod_cast (show z-1+1=z by omega)
      have he : innerStep m b p j≤0 := by
        change innerPair m b p (((z-1:ℕ):ℝ)+1)-innerPair m b p (z-1:ℕ)≤0
        rw [hcast]
        linarith only [hj]
      have ht := ((innerThreshold_spec m b hm j).2.2.2.1 p hp).mp he
      exact ((innerThreshold_strictMono m b hm).monotone (show i≤ j from by
        change i.val≤ z-1; omega)).trans ht
    · intro i hi
      let j : Fin (b/2) := ⟨z,by omega⟩
      have hj := hmin (z+1) (by omega)
      have he : 0≤ innerStep m b p j := by
        change 0≤ innerPair m b p ((z:ℝ)+1)-innerPair m b p z
        rw [←Nat.cast_succ]
        linarith only [hj]
      have ht := ((innerThreshold_spec m b hm j).2.2.2.2 p hp).mp he
      exact ht.trans ((innerThreshold_strictMono m b hm).monotone (show j≤ i from hi))
  · intro ⟨hl,hr⟩ y hy
    by_cases hleft : y≤ z
    · have H : -(innerPair m b p (y:ℝ))≤ -(innerPair m b p (z:ℝ)) := by
        apply inner_chain (f:=fun i=> -innerPair m b p (i:ℝ)) hleft
        intro i _ hi
        let j : Fin (b/2) := ⟨i,by omega⟩
        have he := ((innerThreshold_spec m b hm j).2.2.2.1 p hp).mpr (hl j hi)
        change innerPair m b p ((i:ℝ)+1)-innerPair m b p i≤0 at he
        push_cast
        linarith only [he]
      linarith only [H]
    · apply inner_chain (f:=fun i=>innerPair m b p (i:ℝ)) (show z≤ y by omega)
      intro i hi hj
      let j : Fin (b/2) := ⟨i,by omega⟩
      have he := ((innerThreshold_spec m b hm j).2.2.2.2 p hp).mpr (hr j hi)
      change 0≤ innerPair m b p ((i:ℝ)+1)-innerPair m b p i at he
      push_cast
      linarith only [he]

theorem inner_threshold_two_slots (m b : ℕ) (hm : 2*b≤ m) (i : Fin (b/2))
    {z : ℕ} (hz : z≤ b/2) :
    innerThresholdCondition m b hm (innerThreshold m b hm i) z ↔
    z=i.val ∨ z=i.val+1 := by
  constructor
  · intro ⟨hl,hr⟩
    by_contra! hn
    have H : z< i.val ∨ i.val+1< z := by omega
    rcases H with H|H
    · let j : Fin (b/2) := ⟨z,by omega⟩
      exact (not_lt_of_ge (hr j le_rfl))
        (innerThreshold_strictMono m b hm (show j< i from H))
    · let j : Fin (b/2) := ⟨i.val+1,by omega⟩
      exact (not_lt_of_ge (hl j H))
        (innerThreshold_strictMono m b hm (show i< j by change i.val< i.val+1; omega))
  · rintro (rfl|rfl)
    · exact ⟨fun j hj=>(innerThreshold_strictMono m b hm).monotone (show j≤ i by
          change j.val≤ i.val; omega),
        fun j hj=>(innerThreshold_strictMono m b hm).monotone (show i≤ j from hj)⟩
    · exact ⟨fun j hj=>(innerThreshold_strictMono m b hm).monotone (show j≤ i by
          change j.val≤ i.val; omega),
        fun j hj=>(innerThreshold_strictMono m b hm).monotone (show i≤ j by
          change i.val≤ j.val; omega)⟩

theorem inner_minimizers_unique_off_threshold {m b z w : ℕ} {p : ℝ}
    (hm : 2*b≤ m) (hz : z≤ b/2) (hw : w≤ b/2)
    (hnot : ∀ i : Fin (b/2), innerThreshold m b hm i≠p)
    (hZ : innerThresholdCondition m b hm p z)
    (hW : innerThresholdCondition m b hm p w) : z=w := by
  by_contra! he
  rcases lt_or_gt_of_ne he with h|h
  · let i : Fin (b/2) := ⟨z,by omega⟩
    exact hnot i (le_antisymm (hW.1 i h) (hZ.2 i le_rfl))
  · let i : Fin (b/2) := ⟨w,by omega⟩
    exact hnot i (le_antisymm (hZ.1 i h) (hW.2 i le_rfl))

theorem inner_balanced_minimal {m b : ℕ} {p : ℝ} (hm : 2*b≤ m)
    (hp : 0< p) (hh : innerPairCutoff m b≤ p) :
    ∀ y≤ b/2, innerPair m b p (b/2:ℕ)≤ innerPair m b p y := by
  apply (innerPair_minimal_iff hm hp (le_refl (b/2))).mpr
  constructor
  · intro i hi
    exact (innerThreshold_spec m b hm i).2.1.le.trans hh
  · intro i hi
    exact False.elim ((not_le_of_gt i.isLt) hi)

/-- Odd-centre first threshold precedes 2; all remaining thresholds follow it. -/
theorem inner_odd_first_threshold {h : ℕ} (hh : 2≤ h) :
    innerThreshold (2*h+1) h (by omega) (⟨0,by omega⟩ : Fin (h/2))<2 := by
  let i : Fin (h/2) := ⟨0,by omega⟩
  have H := (innerStep_two_sign (m:=2*h+1) (b:=h) (z:=0) i.isLt).2
  have hstep : innerStep (2*h+1) h 2 i<0 := by
    change innerStep (2*h+1) h 2 0<0
    by_contra! hn
    have hR := H.mp hn
    push_cast at hR
    nlinarith only [hR]
  apply lt_of_not_ge
  intro hge
  have H' := ((innerThreshold_spec (2*h+1) h (by omega) i).2.2.2.2 2 (by norm_num)).mpr hge
  exact (not_lt_of_ge H') hstep

theorem inner_odd_later_threshold {h : ℕ} (i : Fin (h/2)) (hi : 0< i.val) :
    2< innerThreshold (2*h+1) h (by omega) i := by
  have hh : 2*(i.val+1)≤ h := by omega
  have hiR : (1:ℝ)≤ i.val := by exact_mod_cast (show 1≤ i.val by omega)
  have hhR : 2*((i.val:ℝ)+1)≤ h := by exact_mod_cast hh
  have hsmall : 4≤(h:ℝ) := by linarith
  have H := (innerStep_two_sign (m:=2*h+1) (b:=h) (z:=i.val) i.isLt).1
  have hstep : 0< innerStep (2*h+1) h 2 i := by
    by_contra! hn
    have hR := H.mp hn
    push_cast at hR
    have h1 : 0≤((i.val:ℝ)-1)*((h:ℝ)-(i.val:ℝ)-1) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0≤((i.val:ℝ)-1)*((h:ℝ)-(i.val:ℝ)-3) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hR,h1,h2,hsmall]
  apply lt_of_not_ge
  intro hge
  have H' := ((innerThreshold_spec (2*h+1) h (by omega) i).2.2.2.1 2 (by norm_num)).mpr hge
  exact (not_lt_of_ge H') hstep

#print axioms innerStep_threshold
#print axioms innerThreshold_strictMono
#print axioms innerPair_minimal_iff
#print axioms inner_threshold_two_slots
#print axioms inner_minimizers_unique_off_threshold
#print axioms inner_balanced_minimal
#print axioms inner_odd_first_threshold
#print axioms inner_odd_later_threshold
end
end SparsePartition.RealPower
