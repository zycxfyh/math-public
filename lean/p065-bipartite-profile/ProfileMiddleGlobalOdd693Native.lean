import ProfileMiddleGlobalOdd693Derivative

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators
open SimpleGraph

lemma inter_pair_gap_693 {m x y : ℕ} {p delta : ℝ} (hm : 2  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (hx : 2*x  ≤  m) (hy : 2*y  ≤  m) (hs : x+y=m/2) :
    ∃ r : ℝ, 1/2  ≤  r ∧ r  ≤  1 ∧
      interCut p r+delta < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m)+(55/32)*((m%2:ℕ):ℝ)/m := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let X : ℝ := (x:ℝ)/m
  let Y : ℝ := (y:ℝ)/m
  let E : ℝ := ((m%2:ℕ):ℝ)/(2*m)
  have hX : 0  ≤  X := by dsimp [X]; positivity
  have hY : 0  ≤  Y := by dsimp [Y]; positivity
  have hE : 0  ≤  E := by dsimp [E]; positivity
  have hsumR : (x:ℝ)+(y:ℝ)=((m/2:ℕ):ℝ) := by exact_mod_cast hs
  have hdivR : 2*((m/2:ℕ):ℝ)+((m%2:ℕ):ℝ)=m := by
    exact_mod_cast (show 2*(m/2)+m%2=m by omega)
  have hsum : X+Y+E=1/2 := by
    dsimp [X,Y,E]
    field_simp [hmR.ne']
    nlinarith only [hsumR,hdivR]
  let z := min X (Y+E)
  have hz : 0  ≤  z := le_min hX (add_nonneg hY hE)
  have hz1 : z  ≤  1/4 := by
    by_cases H : X  ≤  Y+E
    · dsimp [z]; rw [min_eq_left H]; linarith
    · dsimp [z]; rw [min_eq_right (by linarith : Y+E ≤ X)]; linarith
  have he : interPair p z=interF p X+interF p (Y+E) := by
    by_cases H : X  ≤  Y+E
    · dsimp [z,interPair]; rw [min_eq_left H,show 1/2-X=Y+E by linarith]
    · dsimp [z,interPair]
      rw [min_eq_right (by linarith : Y+E ≤ X),show 1/2-(Y+E)=X by linarith,add_comm]
  obtain ⟨r,hr,hr1,H⟩ := hgap z hz hz1
  have hinc := interD_lipschitz_55_16 hp hp3 hY (show Y ≤ Y+E by linarith) (show Y+E  ≤  1/2 by linarith)
  rw [he] at H
  refine ⟨r,hr,hr1,?_⟩
  change interCut p r+delta < interF p X+interF p Y+(55/32)*((m%2:ℕ):ℝ)/m
  have hE' : (55/16)*((Y+E)-Y)=(55/32)*((m%2:ℕ):ℝ)/m := by dsimp [E]; ring
  linarith only [H,hinc,hE']

/-- Parameterized exact integer guard. No empirical size scanning. -/
lemma inter_error_693_of {m n o : ℕ} {delta : ℝ}
    (hm : (m%2=0 ∧ n  ≤  m) ∨ o  ≤  m) (hn : 0 < n) (hno : n  ≤  o)
    (hEven : 26/(3*(n:ℝ)^2) < delta)
    (hOdd : 26/(3*(o:ℝ)^2)+(55/32)/(o:ℝ) < delta) :
    26/(3*(m:ℝ)^2)+(55/32)*((m%2:ℕ):ℝ)/m < delta := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hoR : 0 < (o:ℝ) := by exact_mod_cast (show 0 < o by omega)
  have hm0 : 0 < m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hratio {v : ℕ} (hv : 0 < v) (hvm : v  ≤  m) :
      26/(3*(m:ℝ)^2)  ≤  26/(3*(v:ℝ)^2) := by
    have hR : (v:ℝ)  ≤  m := by exact_mod_cast hvm
    have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
    have hSq : 3*(v:ℝ)^2  ≤  3*(m:ℝ)^2 := by
      nlinarith only [hR,mul_nonneg (sub_nonneg.mpr hR) (show 0  ≤  (m:ℝ)+v by linarith)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hSq
  by_cases H : m%2=0
  · have hL : n  ≤  m := by rcases hm with ⟨_,h⟩|h <;> omega
    have hdiv := hratio hn hL
    rw [H]; push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,add_zero]
    exact hdiv.trans_lt hEven
  · have hL : o  ≤  m := by rcases hm with ⟨h,_⟩|h; contradiction; exact h
    have hR : (o:ℝ)  ≤  m := by exact_mod_cast hL
    have hdiv := hratio (show 0 < o by omega) hL
    have hdiv2 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 55/32 by norm_num) hoR hR
    rw [show m%2=1 by omega]; push_cast
    norm_num at hOdd ⊢
    linarith only [hdiv,hdiv2,hOdd]

/-- The new strict finite outer estimate plus the previous checked
central candidate/trim/complement structure. No new graph model. -/
theorem inter_global_center_guarded_693 {m : ℕ} {p delta : ℝ} (hm : 60  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (herr : 26/(3*(m:ℝ)^2)+(55/32)*((m%2:ℕ):ℝ)/m < delta) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm0 : 0 < m := by omega
  have hp1 : 1  ≤  p := by linarith
  obtain ⟨c,x,y,hC,hx,hy,hxy,hcost⟩ := inter_central_pair_minimum (by omega : 2 ≤ m) hp1
  have small (a : ℕ) (ha : a < m+m/2) : ∃ d, minimumValue p 3 m a=some d ∧ d < c := by
    obtain ⟨d,hd,hall⟩ := inter_minimum_exists hm0 hp1 (a:=a) (by omega)
    refine ⟨d,hd,?_⟩
    by_cases H : a  ≤  m
    · obtain ⟨r,hr,hr1,hpair⟩ := inter_pair_gap_693 (by omega : 2 ≤ m) hp hp3 hgap hx hy hxy
      have HC := inter_outer_cap_tighter hm H hp hp3 hr hr1 hd
      have ht : interCut p r+26/(3*(m:ℝ)^2) < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m) := by linarith only [hpair,herr]
      rw [hcost,interF_scale hm0 (show x ≤ m by omega),interF_scale hm0 (show y ≤ m by omega),←mul_add]
      exact HC.trans_lt (mul_lt_mul_of_pos_left ht (interScale_pos hm0 p))
    · let b := a-m
      obtain ⟨u,v,hu,hv,hs,hlt⟩ := inter_trim_pair hp1 hx hy (b:=b) (by dsimp [b]; omega)
      have hrow : lowCandidate p 3 m (m+b) (F m p u+F m p v) :=
        (inter_low_pair_row hm0 (by dsimp [b]; omega)).mp ⟨u,v,hu,hv,hs,rfl⟩
      have hb : m+b=a := by dsimp [b]; omega
      rw [hb] at hrow
      obtain ⟨q,hq,hqc⟩ := candidate_realized hp1 (by omega : a ≤ 3*m) (Or.inl hrow)
      exact ((hall q hq).trans_eq hqc).trans_lt (hlt.trans_eq hcost.symm)
  have all (a : ℕ) (ha : a ≤ 3*m) :
      minimumValue p 3 m a=some c ∨ ∃ d, minimumValue p 3 m a=some d ∧ d < c := by
    by_cases h : a ≤ m+m/2
    · rcases eq_or_lt_of_le h with rfl|h
      · exact Or.inl hC
      · exact Or.inr (small a h)
    · let b:=3*m-a
      have hb : b ≤ m+m/2 := by dsimp [b]; omega
      rcases eq_or_lt_of_le hb with he|he
      · apply Or.inl
        apply (inter_minimum_complement ha).mpr
        change minimumValue p 3 m b=some c
        rw [he]
        exact hC
      · obtain ⟨d,hd,hlt⟩ := small b he
        exact Or.inr ⟨d,(inter_minimum_complement ha).mpr hd,hlt⟩
  have hmax : maximumValue p 3 m=some c := by
    unfold maximumValue
    apply List.max?_eq_some_iff.mpr
    refine ⟨List.mem_filterMap.mpr ⟨m+m/2,List.mem_range.mpr (by omega),hC⟩,?_⟩
    intro d hd
    obtain ⟨a,ha,had⟩ := List.mem_filterMap.mp hd
    have hA : a ≤ 3*m := by have := List.mem_range.mp ha; omega
    rcases all a hA with he|⟨e,he,hlt⟩
    · exact (Option.some.inj (had.symm.trans he)).le
    · exact (Option.some.inj (had.symm.trans he)).trans_le hlt.le
  refine ⟨c,hC,hmax,?_⟩
  intro a ha
  constructor
  · intro H
    by_cases h : a ≤ m+m/2
    · rcases eq_or_lt_of_le h with rfl|h
      · exact Or.inl rfl
      · obtain ⟨d,hd,hlt⟩ := small a h
        exact False.elim (hlt.ne (Option.some.inj (hd.symm.trans H)))
    · let b := 3*m-a
      have hb : b ≤ m+m/2 := by dsimp [b]; omega
      rcases eq_or_lt_of_le hb with he|he
      · right; dsimp [b] at he; omega
      · obtain ⟨d,hd,hlt⟩ := small b he
        have H' := (inter_minimum_complement ha).mp H
        exact False.elim (hlt.ne (Option.some.inj (hd.symm.trans H')))
  · rintro (rfl|rfl)
    · exact hC
    · apply (inter_minimum_complement ha).mpr
      rw [show 3*m-(2*m-m/2)=m+m/2 by omega]
      exact hC

/-- Original native graph terminal parametrized by the real gap and
certified finite error, so later refinements need no second proof. -/
theorem inter_global_extremizer_guarded_693 {m : ℕ} {p delta : ℝ} (hm : 60  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (herr : 26/(3*(m:ℝ)^2)+(55/32)*((m%2:ℕ):ℝ)/m < delta) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  obtain ⟨c,_,hmax,H⟩ := inter_global_center_guarded_693 hm hp hp3 hgap herr
  refine ⟨c,hmax,?_⟩
  intro a ha G hG
  rw [bipartite_norm_extremizer_iff (by omega) (by omega : 2 ≤ m) (by linarith) ha hG hmax,H a ha]

def interGate693 (m : ℕ) : Prop := (m%2=0 ∧ 60 ≤ m) ∨ 693 ≤ m

lemma inter_gate693_error {m : ℕ} (hm : interGate693 m) :
    26/(3*(m:ℝ)^2)+(55/32)*((m%2:ℕ):ℝ)/m < 1/400 :=
  inter_error_693_of (n:=60) (o:=693) (delta:=1/400) hm
    (by omega) (by omega) (by norm_num) (by norm_num)

theorem inter_global_center_60_693 {m : ℕ} {p : ℝ} (hm : interGate693 m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm60 : 60 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/400) := fun _ hx hx1=>inter_uniform_gap_tighter hp hp3 hx hx1
  exact inter_global_center_guarded_693 hm60 hp hp3 hgap (inter_gate693_error hm)

theorem inter_global_extremizer_60_693 {m : ℕ} {p : ℝ} (hm : interGate693 m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  have hm60 : 60 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/400) := fun _ hx hx1=>inter_uniform_gap_tighter hp hp3 hx hx1
  exact inter_global_extremizer_guarded_693 hm60 hp hp3 hgap (inter_gate693_error hm)

#print axioms inter_pair_gap_693
#print axioms inter_error_693_of
#print axioms inter_global_center_guarded_693
#print axioms inter_global_extremizer_guarded_693
#print axioms inter_gate693_error
#print axioms inter_global_center_60_693
#print axioms inter_global_extremizer_60_693
end
end SparsePartition.RealPower
