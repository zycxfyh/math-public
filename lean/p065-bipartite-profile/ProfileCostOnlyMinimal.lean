import ProfileInnerPowerNative

open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section
variable {I : Type*} [Fintype I]

/-- Ordinary minimum of the original cost. Unlike the earlier
minimal predicate, this does not select a squares-maximal tiebreak. -/
def costOnlyMinimal (m a : ℕ) (p : ℝ) (x : I→ℕ) : Prop :=
  feasible m a x ∧ ∀ y : I→ℕ, feasible m a y → cost m p x ≤ cost m p y

theorem costOnly_pair {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hx : costOnlyMinimal m a p x) [DecidableEq I] {i j : I} (hij : i≠j)
    {u v : ℕ} (hu : u≤m) (hv : v≤m) (hs : u+v=x i+x j) :
    F m p (x i)+F m p (x j) ≤ F m p u+F m p v := by
  have hf := feasible_replace hx.1 hij hu hv hs
  have hm := hx.2 _ hf
  have he := sum_replace (fun n=>F m p n) x hij u v
  change cost m p (replace x i j u v)+_ = cost m p x+_ at he
  linarith

theorem costOnly_complement {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hx : costOnlyMinimal m a p x) :
    costOnlyMinimal m (Fintype.card I*m-a) p (complement m x) := by
  have ha := feasible_card hx.1
  refine ⟨complement_feasible hx.1,?_⟩
  intro y hy
  have hy' := complement_feasible hy
  rw [show Fintype.card I*m-(Fintype.card I*m-a)=a by omega] at hy'
  simpa only [cost_complement hx.1.1,cost_complement hy.1] using hx.2 _ hy'

lemma costOnly_forbid_low_high {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hp : 1≤p) (hx : costOnlyMinimal m a p x)
    {i j : I} (hij : i≠j) (hi : 0<x i) (hj : x j<m)
    (hlo : 2*x i≤m) (hhi : m≤2*x j) : False := by
  classical
  have h := costOnly_pair hx hij (u:=x i-1) (v:=x j+1) (by omega) (by omega) (by omega)
  have hi' : F m p (x i-1:ℕ)<F m p (x i) := by
    apply low_strict hp (by positivity) ?_ ?_
    · exact_mod_cast (show x i-1<x i by omega)
    · exact_mod_cast hlo
  have hj' : F m p (m-(x j+1):ℕ)<F m p (m-x j:ℕ) := by
    apply low_strict hp (by positivity) ?_ ?_
    · exact_mod_cast (show m-(x j+1)<m-x j by omega)
    · exact_mod_cast (show 2*(m-x j)≤m by omega)
  rw [Nat.cast_sub (show x j+1≤m by omega),symmetry,Nat.cast_sub (hx.1.1 j),symmetry] at hj'
  linarith

theorem costOnly_low_orientation {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hp : 1≤p) (hx : costOnlyMinimal m a p x) :
    lowForm m x ∨ lowForm m (complement m x) := by
  classical
  by_cases h : ∃ i, 0<x i ∧ x i<m ∧ 2*x i≤m
  · left
    obtain ⟨i,hi,_,hli⟩ := h
    intro j
    by_cases hj : x j=m
    · exact Or.inl hj
    right
    by_cases he : j=i
    · subst j; exact hli
    by_contra! hbad
    exact costOnly_forbid_low_high hp hx (Ne.symm he) hi (lt_of_le_of_ne (hx.1.1 j) hj) hli (by omega)
  · right
    intro j
    by_cases hz : x j=0
    · left; simp [complement,hz]
    right
    by_cases he : x j=m
    · simp [complement,he]
    have hhi : m<2*x j := by
      by_contra! hn
      exact h ⟨j,by omega,lt_of_le_of_ne (hx.1.1 j) he,hn⟩
    unfold complement
    have := hx.1.1 j
    omega

theorem costOnly_residual_mass_lt {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : costOnlyMinimal m a p x) (hl : lowForm m x) :
    (∑ i∈lowSet m x,x i)<m := by
  classical
  let S := lowSet m x
  let b := ∑ i∈S,x i
  by_contra! hbig
  have hb : m≤b := hbig
  obtain ⟨j,hj,hpositive⟩ : ∃ j∈S,0<x j := by
    by_contra! hnone
    have hn : ∀ i∈S,x i=0 := fun i hi => Nat.eq_zero_of_le_zero (hnone i hi)
    have hh : b=0 := Finset.sum_eq_zero hn
    omega
  let T := S.erase j
  have hsplit : (∑ i∈T,x i)+x j=b := Finset.sum_erase_add S x hj
  obtain ⟨y,hy,hfixed,hys⟩ := trim T x (b-m) (by
    have := hx.1.1 j; omega)
  let z := Function.update y j m
  have hzj : z j=m := by simp [z]
  have hzle (i : I) (hi : i≠j) : z i≤x i := by simpa [z,Function.update,hi] using hy i
  have hzsame (i : I) (hi : i∉S) : z i=x i := by
    have hne : i≠j := by rintro rfl; exact hi hj
    have hT : i∉T := fun hh => hi (Finset.mem_erase.mp hh).2
    simpa [z,Function.update,hne] using hfixed i hT
  have hzsum : ∑ i∈S,z i=b := by
    have hs : ∑ i∈T,z i=∑ i∈T,y i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [z,Function.update,(Finset.mem_erase.mp hi).1]
    have h := Finset.sum_erase_add S z hj
    change (∑ i∈T,z i)+z j=∑ i∈S,z i at h
    rw [hs,hys,hzj] at h
    omega
  have hf : feasible m a z := by
    constructor
    · intro i
      by_cases he : i=j
      · subst i; rw [hzj]
      · exact (hzle i he).trans (hx.1.1 i)
    · let U := (Finset.univ : Finset I) \ S
      have hs : (∑ i∈U,x i)+b=∑ i,x i := Finset.sum_sdiff (f:=x) (Finset.subset_univ S)
      have hz : (∑ i∈U,z i)+(∑ i∈S,z i)=∑ i,z i := Finset.sum_sdiff (f:=z) (Finset.subset_univ S)
      have he : ∑ i∈U,z i=∑ i∈U,x i := Finset.sum_congr rfl (fun i hi => hzsame i (Finset.mem_sdiff.mp hi).2)
      rw [hx.1.2] at hs
      rw [he,hzsum] at hz
      exact hz.symm.trans hs
  have hlj : 2*x j≤m := (hl j).resolve_left (mem_lowSet.mp hj)
  have hstrict : F m p (z j)<F m p (x j) := by
    have hfull : F m p (m:ℝ)=F m p 0 := by simpa only [sub_zero] using symmetry (m:ℝ) p 0
    rw [hzj,hfull]
    have hh := low_strict (m:=(m:ℝ)) (x:=0) (y:=x j) hp (by norm_num)
      (by exact_mod_cast hpositive) (by exact_mod_cast hlj)
    simpa using hh
  have hmono (i : I) : F m p (z i)≤F m p (x i) := by
    by_cases hi : i=j
    · subst i; exact hstrict.le
    by_cases hS : i∈S
    · rcases lt_or_eq_of_le (hzle i hi) with hlt|he
      · exact (low_strict hp (by positivity) (by exact_mod_cast hlt)
          (by exact_mod_cast ((hl i).resolve_left (mem_lowSet.mp hS)))).le
      · rw [he]
    · rw [hzsame i hS]
  have hcontra : cost m p z < cost m p x := by
    unfold cost
    exact Finset.sum_lt_sum (fun i _ => hmono i) ⟨j,Finset.mem_univ j,hstrict⟩
  exact (not_lt_of_ge (hx.2 z hf)) hcontra


theorem costOnly_full_count {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : costOnlyMinimal m a p x) (hl : lowForm m x) :
    a/m=k-(lowSet m x).card := by
  exact div_exact hm (costOnly_residual_mass_lt hm hp hx hl) (low_mass hx.1)

/-- The genuine earlier finite minimum also bounds arbitrary ordinary
minimizers, not only the squares-maximal representative. -/
theorem costOnly_minimum_iff {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : feasible m a x) :
    costOnlyMinimal m a p x ↔ minimumValue p k m a=some (cost m p x) := by
  have ha : a≤k*m := by simpa using feasible_card hx
  obtain ⟨c,hc,hmn,⟨y,hy,hyc⟩,hall⟩ := exact_minimum hm hp ha
  have hmin : minimumValue p k m a=some c := by
    unfold minimumValue
    rw [if_pos ha,List.min?_eq_some_iff]
    exact ⟨values_iff.mpr hc,fun d hd=>hmn d (values_iff.mp hd)⟩
  constructor
  · intro h
    have he := le_antisymm (hall x hx) ((h.2 y hy).trans_eq hyc)
    exact hmin.trans (congrArg some he)
  · intro h
    have he := Option.some.inj (hmin.symm.trans h)
    refine ⟨hx,?_⟩
    rw [←he]
    exact hall

#print axioms costOnly_pair
#print axioms costOnly_complement
#print axioms costOnly_forbid_low_high
#print axioms costOnly_low_orientation
#print axioms costOnly_residual_mass_lt
#print axioms costOnly_full_count
#print axioms costOnly_minimum_iff
end
end SparsePartition.RealPower
