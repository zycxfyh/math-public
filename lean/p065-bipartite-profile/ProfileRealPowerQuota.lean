import ProfileGraph
import ProfileRealPower

open scoped BigOperators
namespace SparsePartition.RealPower

variable {I : Type*} [Fintype I]

noncomputable def cost (m : ℕ) (p : ℝ) (x : I→ℕ) : ℝ :=
  ∑ i, F m p (x i)

def minimal (m a : ℕ) (p : ℝ) (x : I→ℕ) : Prop :=
  feasible m a x ∧
  (∀ y : I→ℕ, feasible m a y → cost m p x ≤ cost m p y) ∧
  (∀ y : I→ℕ, feasible m a y → cost m p y = cost m p x → squares y ≤ squares x)

theorem exists_minimal {m a : ℕ} {x : I→ℕ} (p : ℝ)
    (hx : feasible m a x) : ∃ y : I→ℕ, minimal m a p y := by
  classical
  let encode (v : I→ℕ) (hv : feasible m a v) : I→Fin (m+1) :=
    fun i => ⟨v i,Nat.lt_succ_of_le (hv.1 i)⟩
  let decode (v : I→Fin (m+1)) : I→ℕ := fun i => (v i).val
  let S : Finset (I→Fin (m+1)) := Finset.univ.filter (fun v => feasible m a (decode v))
  have hmem (v : I→ℕ) (hv : feasible m a v) : encode v hv ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  obtain ⟨u,hu,humin⟩ := Finset.exists_min_image S (fun v => cost m p (decode v)) ⟨_,hmem x hx⟩
  let T := S.filter (fun v => cost m p (decode v)=cost m p (decode u))
  have huT : u∈T := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨v,hv,hvmax⟩ := Finset.exists_max_image T (fun w => squares (decode w)) ⟨u,huT⟩
  have hvS := Finset.mem_filter.mp hv
  refine ⟨decode v,(Finset.mem_filter.mp hvS.1).2,?_,?_⟩
  · intro y hy
    let w := encode y hy
    have hw : w∈S := hmem y hy
    have hdecode : decode w=y := rfl
    have hmin : cost m p (decode u)≤cost m p (decode w) := humin w hw
    rw [hdecode] at hmin
    rw [hvS.2]
    exact hmin
  · intro y hy he
    let w := encode y hy
    have hw : w∈S := hmem y hy
    have hdecode : decode w=y := rfl
    have hwT : w∈T := Finset.mem_filter.mpr ⟨hw,by rw [hdecode,he,hvS.2]⟩
    have hsq : squares (decode w)≤squares (decode v) := hvmax w hwT
    rw [hdecode] at hsq
    exact hsq

theorem pair_minimal {m a : ℕ} {p : ℝ} {x : I→ℕ} (hx : minimal m a p x)
    [DecidableEq I] {i j : I} (hij : i≠j) {u v : ℕ} (hu : u≤m) (hv : v≤m)
    (hs : u+v=x i+x j) :
    F m p (x i)+F m p (x j) ≤ F m p u+F m p v ∧
      (F m p (x i)+F m p (x j)=F m p u+F m p v →
       (u:ℤ)^2+(v:ℤ)^2≤(x i:ℤ)^2+(x j:ℤ)^2) := by
  have hf := feasible_replace hx.1 hij hu hv hs
  have hm := hx.2.1 _ hf
  have he := sum_replace (fun n => F m p n) x hij u v
  change cost m p (replace x i j u v)+_ = cost m p x+_ at he
  constructor
  · linarith
  · intro h
    have hcost : cost m p (replace x i j u v)=cost m p x := by linarith
    have hsq := hx.2.2 _ hf hcost
    have he' := sum_replace (fun n => (n:ℤ)^2) x hij u v
    change squares (replace x i j u v)+_ = squares x+_ at he'
    omega

lemma cost_complement {m : ℕ} {p : ℝ} {x : I→ℕ} (hx : ∀ i, x i≤m) :
    cost m p (complement m x)=cost m p x := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  rw [complement, Nat.cast_sub (hx i), symmetry]

theorem complement_minimal {m a : ℕ} {p : ℝ} {x : I→ℕ} (hx : minimal m a p x) :
    minimal m (Fintype.card I*m-a) p (complement m x) := by
  let b := Fintype.card I*m-a
  have hback : Fintype.card I*m-b=a := by
    have := feasible_card hx.1
    dsimp [b]; omega
  refine ⟨complement_feasible hx.1,?_,?_⟩
  · intro y hy
    have hy' := complement_feasible hy
    change feasible m (Fintype.card I*m-b) (complement m y) at hy'
    rw [hback] at hy'
    simpa only [cost_complement hx.1.1,cost_complement hy.1] using hx.2.1 _ hy'
  · intro y hy he
    have hy' := complement_feasible hy
    change feasible m (Fintype.card I*m-b) (complement m y) at hy'
    rw [hback] at hy'
    have hcost : cost m p (complement m y)=cost m p x := by
      simpa only [cost_complement hy.1,cost_complement hx.1.1] using he
    have hs := hx.2.2 _ hy' hcost
    have h1 := complement_squares hy'
    have h2 := complement_squares hx.1
    rw [complement_twice hy.1] at h1
    linarith only [h1,h2,hs]

lemma forbid_low_high {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hp : 1≤p) (hx : minimal m a p x)
    {i j : I} (hij : i≠j) (hi : 0<x i) (hj : x j<m)
    (hlo : 2*x i≤m) (hhi : m≤2*x j) : False := by
  classical
  have h := (pair_minimal hx hij (u:=x i-1) (v:=x j+1) (by omega) (by omega) (by omega)).1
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

theorem low_orientation {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hp : 1≤p) (hx : minimal m a p x) :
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
    exact forbid_low_high hp hx (Ne.symm he) hi (lt_of_le_of_ne (hx.1.1 j) hj) hli (by omega)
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

theorem residual_mass_lt {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : minimal m a p x) (hl : lowForm m x) :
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
  exact (not_lt_of_ge (hx.2.1 z hf)) hcontra

theorem low_tail_after_max [DecidableEq I] {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : m>0) (hp : 1≤p) (hx : minimal m a p x) (hl : lowForm m x)
    {j i l : I} (hj : j∈lowSet m x) (hi : i∈(lowSet m x).erase j)
    (hll : l∈(lowSet m x).erase j)
    (hmax : ∀ t∈lowSet m x,x t≤x j) : x l≤x i+1 := by
  classical
  by_contra! hgap
  have hil : i≠l := by rintro rfl; omega
  have hlj : l≠j := (Finset.mem_erase.mp hll).1
  have hv := hmax l (Finset.mem_erase.mp hll).2
  have hz := (hl j).resolve_left (mem_lowSet.mp hj)
  have hin := (pair_minimal hx hil (u:=x i+1) (v:=x l-1)
    (by omega) (by omega) (by omega)).1
  have hout := pair_minimal hx hlj (u:=x l-1) (v:=x j+1)
    (by omega) (by omega) (by omega)
  have hstrict : F m p (x l)+F m p (x j) <
      F m p (x l-1:ℕ)+F m p (x j+1:ℕ) := by
    rcases lt_or_eq_of_le hout.1 with hh|hh
    · exact hh
    · exfalso
      have hs := hout.2 hh
      have ha : 1≤x l := by omega
      rw [Int.ofNat_sub ha, Nat.cast_add, Nat.cast_one] at hs
      have hb : (x l:ℤ)≤(x j:ℤ) := by exact_mod_cast hv
      nlinarith only [hs,hb]
  have hin' : F m p (x i)+F m p (x l)≤F m p ((x i:ℝ)+1)+F m p (x l-1:ℕ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hin
  have hout' : F m p (x l)+F m p (x j)<F m p (x l-1:ℕ)+F m p ((x j:ℝ)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hstrict
  exact forbid_three_low hp hm (by omega : x i+2≤x l) hv hz hin' hout'

theorem one_exception_low [DecidableEq I] {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : m>0) (hp : 1≤p) (hx : minimal m a p x) (hl : lowForm m x) :
    (lowSet m x).card=0 ∨
      ∃ j∈lowSet m x, ∀ i∈(lowSet m x).erase j,∀ l∈(lowSet m x).erase j, x l≤x i+1 := by
  classical
  rcases (lowSet m x).eq_empty_or_nonempty with he|hne
  · left; simp [he]
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (lowSet m x) x hne
    exact Or.inr ⟨j,hj,fun i hi l hl' => low_tail_after_max hm hp hx hl hj hi hl' hmax⟩

#print axioms residual_mass_lt
#print axioms one_exception_low
end SparsePartition.RealPower
