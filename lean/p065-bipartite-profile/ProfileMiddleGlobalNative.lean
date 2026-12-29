import ProfileMiddleGlobalQuota

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators
open SimpleGraph

lemma inter_minimum_exists {m a : ℕ} {p : ℝ} (hm : 0<m) (hp : 1 ≤ p)
    (ha : a ≤ 3*m) :
    ∃ c, minimumValue p 3 m a=some c ∧
      ∀ x : Fin 3→ℕ, feasible m a x → c ≤ cost m p x := by
  obtain ⟨c,hcand,hmin,_,hall⟩ := exact_minimum hm hp ha
  refine ⟨c,?_,hall⟩
  unfold minimumValue
  rw [if_pos ha]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hcand,fun d hd=>hmin d (values_iff.mp hd)⟩

lemma inter_minimum_complement {m a : ℕ} {p c : ℝ} (ha : a ≤ 3*m) :
    minimumValue p 3 m a=some c ↔ minimumValue p 3 m (3*m-a)=some c := by
  unfold minimumValue
  rw [if_pos ha,if_pos (by omega : 3*m-a ≤ 3*m)]
  simp only [List.min?_eq_some_iff,values_iff,candidate]
  rw [show 3*m-(3*m-a)=a by omega]
  exact ⟨fun H=>⟨H.1.symm,fun d hd=>H.2 d hd.symm⟩,
         fun H=>⟨H.1.symm,fun d hd=>H.2 d hd.symm⟩⟩

lemma inter_outer_cap {m a : ℕ} {p c r : ℝ} (hm : 6 ≤ m) (ha : a ≤ m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) (hr : 1/2 ≤ r) (hr1 : r ≤ 1)
    (hc : minimumValue p 3 m a=some c) :
    c ≤ interScale m p*(interCut p r+32/(m:ℝ)^2) := by
  have hm0 : 0<m := by omega
  have hp1 : 1 ≤ p := by linarith
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have hA0 : 0 ≤ (a:ℝ)/m := by positivity
  have hA1 : (a:ℝ)/m ≤ 1 := (div_le_iff₀ hmR).mpr (by simpa using (show (a:ℝ) ≤ m by exact_mod_cast ha))
  have hs := interScale_pos hm0 p
  obtain ⟨d,hd,hall⟩ := inter_minimum_exists (a:=a) hm0 hp1 (by omega)
  have hdc := Option.some.inj (hd.symm.trans hc)
  subst d
  by_cases H : (a:ℝ)/m ≤ r
  · let d := a/3
    let e := a%3
    let v : Fin 3→ℕ := fun i=>d+if i.val<e then 1 else 0
    have he : e<3 := Nat.mod_lt _ (by omega)
    have hmass : 3*d+e=a := by dsimp [d,e]; omega
    have hd1 : d+1 ≤ m := by omega
    have hv : feasible m a v := by
      constructor
      · intro i
        dsimp [v]; split <;> omega
      · have hh : e=0∨e=1∨e=2 := by omega
        rcases hh with h|h|h <;> simp [v,h,Fin.sum_univ_three] <;> omega
    have hev : cost m p v=interScale m p*interRoundCost p m a := by
      have h0 := interF_scale (p:=p) hm0 (x:=d) (by omega)
      have h1 := interF_scale (p:=p) hm0 (x:=d+1) hd1
      rw [Nat.cast_add,Nat.cast_one] at h1
      unfold cost interRoundCost
      change (∑ i : Fin 3,F m p (v i))=
        interScale m p*((3-(e:ℝ))*interF p ((d:ℝ)/m)+(e:ℝ)*interF p (((d:ℝ)+1)/m))
      have hh : e=0∨e=1∨e=2 := by omega
      rcases hh with h|h|h <;> simp [v,h,Fin.sum_univ_three,h0,h1] <;> ring
    have HT := hall v hv
    rw [hev] at HT
    have hcomp : (a:ℝ)/(3*m) ≤ r/3 := by
      rw [show (a:ℝ)/(3*m)=((a:ℝ)/m)/3 by ring]
      linarith
    have hround := interRoundCost_upper hm ha hp hp3
    have hmono := interF_mono (by linarith : 0 ≤ p) (by positivity : 0 ≤ (a:ℝ)/(3*m)) hcomp (by linarith : r/3 ≤ 1/2)
    have hcut : 3*interF p (r/3) ≤ interCut p r := le_max_right _ _
    exact HT.trans (mul_le_mul_of_nonneg_left (by linarith only [hround,hmono,hcut]) hs.le)
  · let v : Fin 3→ℕ := fun i=>if i=0 then a else 0
    have hv : feasible m a v := by
      constructor
      · intro i
        dsimp [v]; split <;> omega
      · simp [v,Fin.sum_univ_three]
    have HT := hall v hv
    have hvC : cost m p v=F m p a := by
      simp [cost,v,Fin.sum_univ_three,zero_cost hp1]
    rw [hvC,interF_scale hm0 ha] at HT
    have hmono : interF p ((a:ℝ)/m) ≤ interF p r := by
      rw [←interF_symmetry p ((a:ℝ)/m),←interF_symmetry p r]
      exact interF_mono (by linarith) (by linarith) (by linarith) (by linarith)
    have hcut : interF p r ≤ interCut p r := le_max_left _ _
    exact HT.trans (mul_le_mul_of_nonneg_left (by linarith only [hmono,hcut,show 0 ≤ 32/(m:ℝ)^2 by positivity]) hs.le)

def interLarge (m : ℕ) : Prop := (m%2=0 ∧ 140 ≤ m) ∨ 4000 ≤ m

lemma inter_error_small {m : ℕ} (hm : interLarge m) :
    32/(m:ℝ)^2+6*((m%2:ℕ):ℝ)/m<1/600 := by
  have hm0 : 0<m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  by_cases H : m%2=0
  · have hL : 140 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
    have hR : (140:ℝ) ≤ m := by exact_mod_cast hL
    have hSq : (140:ℝ)^2 ≤ (m:ℝ)^2 := by nlinarith only [hR,mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ (m:ℝ)+140 by linarith)]
    have hdiv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 32 by norm_num) (show (0:ℝ)<140^2 by norm_num) hSq
    rw [H]; push_cast
    norm_num at hdiv ⊢
    linarith only [hdiv]
  · have hL : 4000 ≤ m := by rcases hm with ⟨h,_⟩|h; contradiction; exact h
    have hR : (4000:ℝ) ≤ m := by exact_mod_cast hL
    have hSq : (4000:ℝ)^2 ≤ (m:ℝ)^2 := by nlinarith only [hR,mul_nonneg (sub_nonneg.mpr hR) (show 0 ≤ (m:ℝ)+4000 by linarith)]
    have hdiv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 32 by norm_num) (show (0:ℝ)<4000^2 by norm_num) hSq
    have hdiv2 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 6 by norm_num) (show (0:ℝ)<4000 by norm_num) hR
    rw [show m%2=1 by omega]; push_cast
    norm_num at hdiv hdiv2 ⊢
    linarith only [hdiv,hdiv2]

/-- For the entire intermediate exponent interval, the central
smaller shore is strictly better than every other smaller shore. -/
theorem inter_global_center {m : ℕ} {p : ℝ} (hm : interLarge m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm2 : 6 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hm0 : 0<m := by omega
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨c,x,y,hC,hx,hy,hxy,hcost⟩ := inter_central_pair_minimum (by omega : 2 ≤ m) hp1
  have small (a : ℕ) (ha : a<m+m/2) : ∃ d, minimumValue p 3 m a=some d ∧ d<c := by
    obtain ⟨d,hd,hall⟩ := inter_minimum_exists hm0 hp1 (a:=a) (by omega)
    refine ⟨d,hd,?_⟩
    by_cases H : a ≤ m
    · obtain ⟨r,hr,hr1,hgap⟩ := inter_pair_gap (by omega : 2 ≤ m) hp hp3 hx hy hxy
      have HC := inter_outer_cap hm2 H hp hp3 hr hr1 hd
      have herr := inter_error_small hm
      have ht : interCut p r+32/(m:ℝ)^2 < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m) := by linarith only [hgap,herr]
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
      minimumValue p 3 m a=some c ∨ ∃ d, minimumValue p 3 m a=some d ∧ d<c := by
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

/-- Exact original native bipartite graph extremizers, not arbitrary
triangle-free graphs or an executable comparison oracle for real p. -/
theorem inter_global_extremizer_iff {m : ℕ} {p : ℝ} (hm : interLarge m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  have hm2 : 2 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  obtain ⟨c,hC,hmax,H⟩ := inter_global_center hm hp hp3
  refine ⟨c,hmax,?_⟩
  intro a ha G hG
  rw [bipartite_norm_extremizer_iff (by omega) hm2 (by linarith) ha hG hmax,H a ha]

#print axioms inter_outer_cap
#print axioms inter_error_small
#print axioms inter_global_center
#print axioms inter_global_extremizer_iff
end
end SparsePartition.RealPower

