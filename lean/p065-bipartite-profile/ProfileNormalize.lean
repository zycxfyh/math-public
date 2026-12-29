import ProfileQuota
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace SparsePartition
variable {I : Type*} [Fintype I]
def complement (m : ℕ) (x : I→ℕ) := fun i => m-x i
lemma complement_feasible {m a : ℕ} {x : I→ℕ} (hx : feasible m a x) :
    feasible m (Fintype.card I*m-a) (complement m x) := by
  constructor
  · intro i; simp [complement]
  · have he : (∑ i, complement m x i)+(∑ i, x i) = Fintype.card I*m := by
      rw [← Finset.sum_add_distrib]
      have he' : ∀ i, complement m x i+x i=m := fun i => Nat.sub_add_cancel (hx.1 i)
      simp [he']
    rw [hx.2] at he
    omega
lemma feasible_card {m a : ℕ} {x : I→ℕ} (hx : feasible m a x) :
    a≤Fintype.card I*m := by
  rw [←hx.2]
  simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=x) (g:=fun _ => m) (fun i _ => hx.1 i)
lemma complement_twice {m : ℕ} {x : I→ℕ} (hx : ∀ i, x i≤m) :
    complement m (complement m x)=x := by
  funext i; simp only [complement]; have := hx i; omega
lemma complement_score {m : ℕ} {x : I→ℕ} (hx : ∀ i, x i≤m) :
    score m (complement m x)=score m x := by
  unfold score
  apply Finset.sum_congr rfl
  intro i _
  rw [complement, Int.ofNat_sub (hx i), f_complement]
lemma complement_squares {m a : ℕ} {x : I→ℕ} (hx : feasible m a x) :
    squares (complement m x) + 2*(m:ℤ)*a =
    (Fintype.card I:ℤ)*(m:ℤ)^2+squares x := by
  have he : (∑ i, (x i:ℤ)) = a := by rw [← Nat.cast_sum, hx.2]
  rw [← he, Finset.mul_sum]
  unfold squares
  have hc : (∑ _ : I, (m:ℤ)^2) = (Fintype.card I:ℤ)*(m:ℤ)^2 := by simp [nsmul_eq_mul]
  rw [← Finset.sum_add_distrib, ← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [complement, Int.ofNat_sub (hx.1 i)]
  ring
lemma complement_optimal {m a : ℕ} {x : I→ℕ} (hx : optimal m a x) :
    optimal m (Fintype.card I*m-a) (complement m x) := by
  have ha := feasible_card hx.1
  refine ⟨complement_feasible hx.1, ?_, ?_⟩
  · intro z hz
    have hf := complement_feasible hz
    rw [show Fintype.card I*m-(Fintype.card I*m-a)=a by omega] at hf
    simpa [complement_score hx.1.1, complement_score hz.1] using hx.2.1 _ hf
  · intro z hz he
    have hf := complement_feasible hz
    rw [show Fintype.card I*m-(Fintype.card I*m-a)=a by omega] at hf
    have hscore : score m (complement m z)=score m x := by
      simpa [complement_score hz.1,complement_score hx.1.1] using he
    have hs := hx.2.2 _ hf hscore
    have h₁ := complement_squares hf
    have h₂ := complement_squares hx.1
    rw [complement_twice hz.1] at h₁
    linarith only [hs,h₁,h₂]

def lowForm (m : ℕ) (x : I→ℕ) : Prop := ∀ i, x i=m ∨ 2*x i≤m
noncomputable def lowSet (m : ℕ) (x : I→ℕ) : Finset I :=
  Finset.univ.filter (fun i => x i ≠ m)
lemma mem_lowSet {m : ℕ} {x : I→ℕ} {i : I} :
    i∈lowSet m x ↔ x i ≠ m := by classical simp [lowSet]
lemma low_or_complement {m a : ℕ} {x : I→ℕ} (hx : optimal m a x) :
    lowForm m x ∨ lowForm m (complement m x) := by
  classical
  by_cases h : ∃ i, 0<x i ∧ x i<m ∧ 2*x i≤m
  · left
    obtain ⟨i,hi,him,hlo⟩ := h
    intro j
    by_cases hj : x j=m
    · exact Or.inl hj
    right
    by_cases hij : i=j
    · simpa [←hij] using hlo
    have hjm : x j<m := lt_of_le_of_ne (hx.1.1 j) hj
    by_contra hh
    exact low_high_excluded hx hij hi hjm hlo (by omega)
  · right
    intro i
    have hb := hx.1.1 i
    by_cases hi : x i=0
    · left; simp [complement,hi]
    right
    by_cases hm : x i=m
    · simp [complement,hm]
    have hn : ¬(2*x i≤m) := fun he => h ⟨i,by omega,by omega,he⟩
    simp only [complement]; omega

/-- Bounded trimming of a finite family: no new mass outside the given set. -/
lemma trim [DecidableEq I] (S : Finset I) (x : I→ℕ) (b : ℕ)
    (hb : b≤∑ i∈S, x i) :
    ∃ y : I→ℕ, (∀ i, y i≤x i) ∧ (∀ i∉S, y i=x i) ∧ ∑ i∈S, y i=b := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    simp at hb
    exact ⟨x,fun _=>le_rfl,fun _ _=>rfl,by simp [hb]⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at hb
    let u := min (x i) b
    have ht : b-u≤∑ j∈S, x j := by
      dsimp [u]; omega
    obtain ⟨y,hy,hout,hs⟩ := ih (b-u) ht
    refine ⟨Function.update y i u, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j=i
      · subst j; simp [u]
      · simpa [Function.update, hj] using hy j
    · intro j hj
      have hh : j≠i ∧ j∉S := by simpa [Finset.mem_insert] using hj
      simpa [Function.update, hh.1] using hout j hh.2
    · rw [Finset.sum_insert hi]
      simp only [Function.update_self]
      have he : (∑ j∈S, Function.update y i u j) = ∑ j∈S, y j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≠i := by rintro rfl; contradiction
        simp [Function.update, hj']
      rw [he,hs]
      have : u≤b := min_le_right _ _
      omega

lemma residual_small {m a : ℕ} {x : I→ℕ} (hm : 0<m)
    (hx : optimal m a x) (hl : lowForm m x) :
    (∑ i∈lowSet m x, x i) < m := by
  classical
  let S := lowSet m x
  let b := ∑ i∈S, x i
  change b<m
  by_contra hn
  have hb : m≤b := by omega
  have hp : ∃ j∈S, 0<x j := by
    by_contra h
    have hz : ∀ j∈S, x j=0 := by
      intro j hj
      by_contra h'
      exact h ⟨j,hj,by omega⟩
    have he : b=0 := Finset.sum_eq_zero hz
    omega
  obtain ⟨j,hj,hpos⟩ := hp
  have hj' := mem_lowSet.mp hj
  have hlow : 2*x j≤m := (hl j).resolve_left hj'
  let T := S.erase j
  have hsplit := Finset.sum_erase_add S x hj
  change (∑ i∈T, x i)+x j=b at hsplit
  have ht : b-m≤∑ i∈T, x i := by
    have hh := hx.1.1 j
    omega
  obtain ⟨y,hy,hout,hysum⟩ := trim T x (b-m) ht
  let z := Function.update y j m
  have hzout : ∀ i∉S, z i=x i := by
    intro i hi
    have hij : i≠j := by rintro rfl; contradiction
    have hiT : i∉T := fun h => hi ((Finset.mem_erase.mp h).2)
    simp [z,Function.update, hij,hout i hiT]
  have hzS : ∑ i∈S, z i=b := by
    have he := Finset.sum_erase_add S z hj
    change (∑ i∈T,z i)+z j = ∑ i∈S,z i at he
    have ht' : ∑ i∈T,z i=∑ i∈T,y i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [z,Function.update, (Finset.mem_erase.mp hi).1]
    rw [ht',hysum,show z j=m by simp [z]] at he
    omega
  have hfeas : feasible m a z := by
    constructor
    · intro i
      by_cases hi : i=j
      · subst i; simp [z]
      simpa [z,Function.update, hi] using (hy i).trans (hx.1.1 i)
    · let U := (Finset.univ : Finset I) \ S
      have he₁ := Finset.sum_sdiff (f:=x) (Finset.subset_univ S)
      have he₂ := Finset.sum_sdiff (f:=z) (Finset.subset_univ S)
      have he₃ : ∑ i∈U, z i = ∑ i∈U,x i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hzout i (Finset.mem_sdiff.mp hi).2
      change (∑ i∈U, x i)+b=∑ i,x i at he₁
      change (∑ i∈U, z i)+(∑ i∈S,z i)=∑ i,z i at he₂
      rw [hx.1.2] at he₁
      rw [he₃,hzS] at he₂
      omega
  have hlt : ∀ i, f m (z i)≤f m (x i) := by
    intro i
    by_cases hi : i∈S
    · by_cases hij : i=j
      · subst i; rw [show z j=m by simp [z], f_full]; exact sq_nonneg _
      · have hzi : z i≤x i := by simpa [z,Function.update, hij] using hy i
        have hxi := (hl i).resolve_left (mem_lowSet.mp hi)
        exact f_mono (by omega) (by omega) (by omega)
    · rw [hzout i hi]
  have hstrict : f m (z j)<f m (x j) := by
    rw [show z j=m by simp [z], f_full]
    simpa only [f_zero] using f_strict (m:=(m:ℤ)) (x:=0) (y:=x j) (by omega) (by omega) (by omega)
  have he₁ := Finset.sum_erase_add (Finset.univ : Finset I) (fun i => f m (z i)) (Finset.mem_univ j)
  have he₂ := Finset.sum_erase_add (Finset.univ : Finset I) (fun i => f m (x i)) (Finset.mem_univ j)
  have he₃ := Finset.sum_le_sum (s:= (Finset.univ : Finset I).erase j) (fun i _ => hlt i)
  have hbad := hx.2.1 z hfeas
  unfold score at hbad
  omega

lemma low_central_unique {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    (hl : lowForm m x) {i j : I} (hi : i∈lowSet m x) (hj : j∈lowSet m x)
    (hci : central m (x i)) (hcj : central m (x j)) : i=j := by
  classical
  by_contra h
  rcases le_total (x j) (x i) with hji|hij
  · exact central_pair_excluded hx h hji ((hl i).resolve_left (mem_lowSet.mp hi)) hcj
  · exact central_pair_excluded hx (Ne.symm h) hij ((hl j).resolve_left (mem_lowSet.mp hj)) hci

lemma low_tail_close {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    (hl : lowForm m x) {i j : I} (hi : i∈lowSet m x) (hj : j∈lowSet m x)
    (hci : ¬central m (x i)) (hcj : ¬central m (x j)) : x j≤x i+1 := by
  classical
  by_cases h : i=j
  · simp [h]
  by_cases hle : x i≤x j
  · exact tail_pair_close hx h hle ((hl j).resolve_left (mem_lowSet.mp hj)) hcj
  · omega
end SparsePartition
