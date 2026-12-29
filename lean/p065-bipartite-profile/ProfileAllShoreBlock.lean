import ProfileAllShoreCross
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- Scores on each full block of smaller shores. The outer block has
a singleton second score, the others have a complementary rounded row. -/
def shoreBlockA (p : ℝ) (k m r b : ℕ) : ℝ :=
  generalBalancedScore p m (k-r) b

def shoreBlockD (p : ℝ) (k m r b : ℕ) : ℝ :=
  if r=0 then F m p b else generalBalancedScore p m (r+1) (m-b)

def shoreBlockLo (m r : ℕ) : ℕ := if r=0 then m/2 else 0

lemma shoreScore_pure (p : ℝ) (k m r : ℕ) :
    allShoreScore p k m (r*m)=0 := by
  simp [allShoreScore]

lemma shoreB_nonneg {p : ℝ} {m s b : ℕ} (hm : 2≤m)
    (hp : 1≤p) (hs : 2≤s) (hb : b≤m) :
    0≤generalBalancedScore p m s b := by
  rw [←allShore_B_zero p m s hp]
  exact allShore_balanced_weak hm hp hs 0 b (Nat.zero_le _) hb

/-- Pure endpoints and every nonpure row are tied to the previously
verified exact allShoreScore, not to a simplified candidate scorer. -/
theorem shoreBlock_value {p : ℝ} {k m r b : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : (5:ℝ)/2≤p) (hr : r+2≤k) (hb : b≤m) :
    allShoreScore p k m (r*m+b)=
      min (shoreBlockA p k m r b) (shoreBlockD p k m r b) := by
  have hp1 : 1≤p := by linarith
  have hs : 2≤k-r := by omega
  have hm0 : 0<m := by omega
  by_cases h0 : b=0
  · subst b
    rw [Nat.add_zero,shoreScore_pure]
    unfold shoreBlockA shoreBlockD
    rw [allShore_B_zero p m (k-r) hp1]
    apply (min_eq_left ?_).symm
    split_ifs with hR
    · rw [Nat.cast_zero,zero_cost hp1]
    · exact shoreB_nonneg hm hp1 (by omega : 2≤r+1) (Nat.sub_le _ _)
  by_cases hM : b=m
  · subst b
    rw [show r*m+m=(r+1)*m by ring,shoreScore_pure]
    unfold shoreBlockA shoreBlockD
    split_ifs with hR
    · rw [full_cost m hp1]
      exact (min_eq_right (shoreB_nonneg hm hp1 hs le_rfl)).symm
    · rw [Nat.sub_self,allShore_B_zero p m (r+1) hp1]
      exact (min_eq_right (shoreB_nonneg hm hp1 hs le_rfl)).symm
  have hbm : b<m := by omega
  by_cases hR : r=0
  · subst r
    simp only [Nat.zero_mul,zero_add,shoreBlockA,shoreBlockD,Nat.sub_zero,ite_true]
    unfold allShoreScore generalOuterScore
    rw [Nat.mod_eq_of_lt hbm,if_neg h0,if_pos hb]
  · let a := r*m+b
    have hdiv : a/m=r := div_exact hm0 hbm rfl
    have hmod : a%m=b := by
      have H := Nat.mod_add_div a m
      rw [hdiv,Nat.mul_comm m r] at H
      change a%m+r*m=r*m+b at H
      omega
    have haM : m<a := by
      have H := Nat.mul_le_mul_right m (show 1≤r by omega)
      rw [Nat.one_mul] at H
      dsimp [a]; omega
    have hcM : m<k*m-a := by
      have H := Nat.mul_le_mul_right m hr
      rw [Nat.add_mul] at H
      dsimp [a]; omega
    change allShoreScore p k m a=_
    unfold allShoreScore shoreBlockA shoreBlockD
    rw [hmod,hdiv,if_neg h0,if_neg (not_le_of_gt haM),if_neg (not_le_of_gt hcM),if_neg hR]

lemma shoreBlock_A_mono {p : ℝ} {k m r a b : ℕ} (hm : 2≤m)
    (hp : 1≤p) (hr : r+2≤k) (hab : a≤b) (hb : b≤m) :
    shoreBlockA p k m r a≤shoreBlockA p k m r b :=
  allShore_balanced_weak hm hp (by omega : 2≤k-r) a b hab hb

lemma shoreBlock_D_anti {p : ℝ} {k m r a b : ℕ} (hm : 2≤m)
    (hp : 1≤p) (hlo : shoreBlockLo m r≤a) (hab : a≤b) (hb : b≤m) :
    shoreBlockD p k m r b≤shoreBlockD p k m r a := by
  unfold shoreBlockD
  split_ifs with h
  · simp [shoreBlockLo,h] at hlo
    exact after_center_antitone hp hlo hab hb
  · exact allShore_balanced_weak hm hp (by omega : 2≤r+1) (m-b) (m-a)
      (by omega) (by omega)

lemma shoreBlock_bracket {p : ℝ} {k m r : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : (5:ℝ)/2≤p) (hr : r+2≤k) :
    shoreBlockLo m r<m ∧
      shoreBlockA p k m r (shoreBlockLo m r)≤shoreBlockD p k m r (shoreBlockLo m r) ∧
      shoreBlockD p k m r m<shoreBlockA p k m r m := by
  have hp1 : 1≤p := by linarith
  have hend := allShore_B_end_pos hm hp1 (by omega : 2≤k-r)
  by_cases h : r=0
  · subst r
    simp only [shoreBlockLo,shoreBlockA,shoreBlockD,ite_true,Nat.sub_zero]
    refine ⟨by omega,allShore_outer_half hm hk hp,?_⟩
    rw [full_cost m hp1]
    simpa using hend
  · simp only [shoreBlockLo,shoreBlockA,shoreBlockD,if_neg h,Nat.sub_zero,Nat.sub_self,
      allShore_B_zero p m (k-r) hp1,allShore_B_zero p m (r+1) hp1]
    exact ⟨by omega,shoreB_nonneg hm hp1 (by omega : 2≤r+1) le_rfl,hend⟩

/-- The last crossing is not assumed from the existence of an adjacent
pair: monotonicity proves the iff on the exact permitted interval. -/
def shoreBlockCross (p : ℝ) (k m r j : ℕ) : Prop :=
    shoreBlockLo m r≤j ∧ j<m ∧
    shoreBlockA p k m r j≤shoreBlockD p k m r j ∧
    shoreBlockD p k m r (j+1)<shoreBlockA p k m r (j+1) ∧
    (∀ b,shoreBlockLo m r≤b → b≤m →
      (shoreBlockA p k m r b≤shoreBlockD p k m r b ↔ b≤j))

theorem shoreBlock_cross_of_adjacent {p : ℝ} {k m r j : ℕ}
    (hm : 2≤m) (hp : 1≤p) (hr : r+2≤k)
    (hl : shoreBlockLo m r≤j) (hj : j<m)
    (hA : shoreBlockA p k m r j≤shoreBlockD p k m r j)
    (hD : shoreBlockD p k m r (j+1)<shoreBlockA p k m r (j+1)) :
    shoreBlockCross p k m r j := by
  refine ⟨hl,hj,hA,hD,?_⟩
  intro b hbL hb
  constructor
  · intro H
    by_contra! h
    have hf := shoreBlock_D_anti (k:=k) (p:=p) hm hp (r:=r)
      (a:=j+1) (by omega) (by omega : j+1≤b) hb
    have hg := shoreBlock_A_mono (k:=k) (p:=p) hm hp hr
      (by omega : j+1≤b) hb
    exact (not_le_of_gt (hD.trans_le hg)) (H.trans hf)
  · intro H
    have hf := shoreBlock_A_mono (k:=k) (p:=p) hm hp hr H hj.le
    have hg := shoreBlock_D_anti (k:=k) (p:=p) hm hp hbL H hj.le
    exact (hf.trans hA).trans hg

/-- Exact comparison model only: real comparison is noncomputable.
The existing generic counted bisection theorem is consumed unchanged. -/
def shoreBlockPred (p : ℝ) (k m r b : ℕ) : Bool :=
  by classical exact decide (shoreBlockA p k m r b≤shoreBlockD p k m r b)

def shoreBlockSearch (p : ℝ) (k m r : ℕ) : ℕ×ℕ :=
  bracketSearch (shoreBlockPred p k m r) (shoreBlockLo m r) m

lemma shoreBlockPred_true (p : ℝ) (k m r b : ℕ) :
    shoreBlockPred p k m r b=true ↔ shoreBlockA p k m r b≤shoreBlockD p k m r b := by
  classical
  simp [shoreBlockPred]

theorem shoreBlock_search_correct {p : ℝ} {k m r : ℕ} (hk : 3≤k)
    (hm : 2≤m) (hp : (5:ℝ)/2≤p) (hr : r+2≤k) :
    shoreBlockCross p k m r (shoreBlockSearch p k m r).1 := by
  obtain ⟨hlo,hL,hU⟩ := shoreBlock_bracket hk hm hp hr
  have hl := (shoreBlockPred_true p k m r _).mpr hL
  have hu : shoreBlockPred p k m r m=false := by
    cases h : shoreBlockPred p k m r m with
    | false => rfl
    | true => exact False.elim ((not_le_of_gt hU) ((shoreBlockPred_true p k m r m).mp h))
  have HH := bracketSearch_spec (shoreBlockPred p k m r) (shoreBlockLo m r) m hlo hl hu
  change shoreBlockLo m r≤(shoreBlockSearch p k m r).1 ∧
    (shoreBlockSearch p k m r).1<m ∧
    shoreBlockPred p k m r (shoreBlockSearch p k m r).1=true ∧
    shoreBlockPred p k m r ((shoreBlockSearch p k m r).1+1)=false at HH
  refine shoreBlock_cross_of_adjacent hm (by linarith) hr HH.1 HH.2.1
    ((shoreBlockPred_true p k m r _).mp HH.2.2.1) ?_
  by_contra! H
  have he := (shoreBlockPred_true p k m r _).mpr H
  rw [HH.2.2.2] at he
  contradiction

theorem shoreBlock_search_steps (p : ℝ) (k m r d : ℕ) (h : m≤2^d) :
    (shoreBlockSearch p k m r).2≤d :=
  bracketSearch_steps _ _ _ _ ((Nat.sub_le m (shoreBlockLo m r)).trans h)

/-- True block localization, including the only possible odd endpoint
tie. Strictness is required only away from the two adjacent candidates. -/
theorem shoreBlock_local {p : ℝ} {k m r j b : ℕ}
    (hk : 3≤k) (hm : 2≤m) (hp : (5:ℝ)/2≤p) (hr : r+2≤k)
    (hc : shoreBlockCross p k m r j) (hb : b≤m) :
    let M := allShoreScore p k m
    M (r*m+b)≤max (M (r*m+j)) (M (r*m+(j+1))) ∧
    (M (r*m+b)=max (M (r*m+j)) (M (r*m+(j+1))) →
      b=j ∨ b=j+1) := by
  obtain ⟨hlo,hj,hA,hD,_⟩ := hc
  have hp1 : 1≤p := by linarith
  have hleft (h : b<j) : shoreBlockA p k m r b<shoreBlockA p k m r j :=
    allShore_balanced_strict hp1 (by omega : 2≤k-r) b j h (by omega)
  have hright (h : j+1<b) : shoreBlockD p k m r b<shoreBlockD p k m r (j+1) := by
    unfold shoreBlockD
    split_ifs with hR
    · simp [shoreBlockLo,hR] at hlo
      exact general_argmax_high_strict hp1 (by omega) h hb
    · exact allShore_balanced_strict hp1 (by omega : 2≤r+1) (m-b) (m-(j+1))
        (by omega) (by omega)
  have hx := allShore_cross_local hA hD.le hleft hright
  dsimp only
  rw [shoreBlock_value hk hm hp hr hb,shoreBlock_value hk hm hp hr hj.le,
    shoreBlock_value hk hm hp hr (by omega : j+1≤m),min_eq_left hA,min_eq_right hD.le]
  exact hx

#print axioms shoreBlock_value
#print axioms shoreBlock_cross_of_adjacent
#print axioms shoreBlock_search_correct
#print axioms shoreBlock_search_steps
#print axioms shoreBlock_local
end
end SparsePartition.RealPower
