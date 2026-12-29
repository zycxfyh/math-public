import ProfileArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pi

open scoped BigOperators
namespace SparsePartition
variable {I : Type*} [Fintype I]
def feasible (m a : ℕ) (x : I → ℕ) : Prop :=
  (∀ i, x i ≤ m) ∧ ∑ i, x i = a
def score (m : ℕ) (x : I → ℕ) : ℤ := ∑ i, f m (x i)
def squares (x : I → ℕ) : ℤ := ∑ i, (x i : ℤ)^2
def optimal (m a : ℕ) (x : I → ℕ) : Prop :=
  feasible m a x ∧ (∀ z : I → ℕ, feasible m a z → score m x ≤ score m z) ∧
  (∀ z : I → ℕ, feasible m a z → score m z = score m x → squares z ≤ squares x)

theorem exists_optimal {m a : ℕ} {x : I → ℕ} (hx : feasible m a x) :
    ∃ y : I → ℕ, optimal m a y := by
  classical
  let S : Finset (I → Fin (m+1)) :=
    Finset.univ.filter (fun g => feasible m a (fun i => (g i).val))
  have hxS : (fun i => (⟨x i, Nat.lt_succ_of_le (hx.1 i)⟩ : Fin (m+1))) ∈ S := by
    simpa [S] using hx
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image S (fun g => score m (fun i => (g i).val)) ⟨_, hxS⟩
  let T := S.filter (fun g => score m (fun i => (g i).val) = score m (fun i => (u i).val))
  have huT : u ∈ T := Finset.mem_filter.mpr ⟨hu,rfl⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image T (fun g => squares (fun i => (g i).val)) ⟨u,huT⟩
  have hv' := Finset.mem_filter.mp hv
  have hfv : feasible m a (fun i => (v i).val) := (Finset.mem_filter.mp hv'.1).2
  refine ⟨fun i => (v i).val, hfv, ?_, ?_⟩
  · intro z hz
    let w : I → Fin (m+1) := fun i => ⟨z i, Nat.lt_succ_of_le (hz.1 i)⟩
    have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    rw [hv'.2]
    exact hmin w hw
  · intro z hz he
    let w : I → Fin (m+1) := fun i => ⟨z i, Nat.lt_succ_of_le (hz.1 i)⟩
    have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hw, he.trans hv'.2⟩
    exact hmax w hwT

section Update
variable [DecidableEq I]
def replace (x : I → ℕ) (i j : I) (u v : ℕ) : I → ℕ :=
  Function.update (Function.update x i u) j v
lemma replace_i {x : I→ℕ} {i j : I} (h : i ≠ j) (u v : ℕ) :
    replace x i j u v i = u := by simp [replace, h]
lemma replace_j (x : I→ℕ) (i j : I) (u v : ℕ) :
    replace x i j u v j = v := by simp [replace]
lemma replace_other {x : I→ℕ} {i j l : I} (hi : l ≠ i) (hj : l ≠ j) (u v : ℕ) :
    replace x i j u v l = x l := by simp [replace, hi, hj]

lemma sum_replace {A : Type*} [AddCommMonoid A] (g : ℕ→A)
    (x : I→ℕ) {i j : I} (h : i ≠ j) (u v : ℕ) :
    (∑ l, g (replace x i j u v l)) + (g (x i)+g (x j)) =
      (∑ l, g (x l)) + (g u+g v) := by
  let S := (Finset.univ : Finset I).erase i
  let T := S.erase j
  have hi : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  have hj : j ∈ S := Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩
  have split : ∀ a : I→A, (∑ l, a l) = (∑ l ∈ T, a l) + a j + a i := by
    intro a
    have h₁ := Finset.sum_erase_add Finset.univ a hi
    have h₂ := Finset.sum_erase_add S a hj
    rw [← h₁, ← h₂]
  rw [split (fun l => g (replace x i j u v l)), split (fun l => g (x l)), replace_i h, replace_j]
  have ht : (∑ l ∈ T, g (replace x i j u v l)) = ∑ l ∈ T, g (x l) := by
    apply Finset.sum_congr rfl
    intro l hl
    have h₁ := Finset.mem_erase.mp hl
    have h₂ := Finset.mem_erase.mp h₁.2
    rw [replace_other h₂.1 h₁.1]
  rw [ht]
  ac_rfl

lemma feasible_replace {m a : ℕ} {x : I→ℕ} (hx : feasible m a x)
    {i j : I} (hij : i ≠ j) {u v : ℕ} (hu : u≤m) (hv : v≤m)
    (hs : u+v=x i+x j) : feasible m a (replace x i j u v) := by
  constructor
  · intro l
    by_cases h₁ : l=i
    · subst l; simpa [replace_i hij] using hu
    by_cases h₂ : l=j
    · subst l; simpa [replace_j] using hv
    rw [replace_other h₁ h₂]
    exact hx.1 _
  · have he := sum_replace id x hij u v
    simp only [id_eq] at he
    rw [hx.2,hs] at he
    omega

lemma optimal_pair {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    {i j : I} (hij : i ≠ j) {u v : ℕ} (hu : u≤m) (hv : v≤m)
    (hs : u+v=x i+x j) :
    f m (x i)+f m (x j) ≤ f m u+f m v ∧
    (f m (x i)+f m (x j) = f m u+f m v →
      (x i : ℤ)^2+(x j : ℤ)^2 ≥ (u:ℤ)^2+(v:ℤ)^2) := by
  have hfeas := feasible_replace hx.1 hij hu hv hs
  have h := hx.2.1 _ hfeas
  have he := sum_replace (fun t => f m t) x hij u v
  change score m (replace x i j u v) + _ = score m x + _ at he
  constructor
  · omega
  · intro hEq
    have hScore : score m (replace x i j u v) = score m x := by omega
    have hsquares := hx.2.2 _ hfeas hScore
    have he₂ := sum_replace (fun t => (t:ℤ)^2) x hij u v
    change squares (replace x i j u v) + _ = squares x + _ at he₂
    omega

lemma low_high_excluded {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    {i j : I} (hij : i ≠ j) (hi : 0<x i) (hj : x j<m)
    (hlo : 2*x i≤m) (hhi : m≤2*x j) : False := by
  have h := (optimal_pair hx hij (u:=x i-1) (v:=x j+1) (by omega) (by omega) (by omega)).1
  have h₁ := f_strict (m:=(m:ℤ)) (x:= (x i:ℤ)-1) (y:=x i) (by omega) (by omega) (by omega)
  have h₂ := f_strict (m:=(m:ℤ)) (x:= (m:ℤ)-x j-1) (y:=(m:ℤ)-x j)
    (by omega) (by omega) (by omega)
  have hc₁ := f_complement m (x j : ℤ)
  have hc₂ := f_complement m ((x j : ℤ)+1)
  rw [show (m:ℤ)-(x j+1)= (m:ℤ)-x j-1 by ring] at hc₂
  push_cast at h
  rw [Int.ofNat_sub (by omega : 1≤x i)] at h
  norm_num at h
  omega

lemma central_pair_excluded {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    {i j : I} (hij : i ≠ j) (hle : x j≤x i)
    (hlo : 2*x i≤m) (hc : central m (x j)) : False := by
  have hj := central_nonzero hc
  have hu : x i+1≤m := by omega
  have hv : x j-1≤m := by omega
  have hs : x i+1+(x j-1)=x i+x j := by omega
  have hp := optimal_pair hx hij hu hv hs
  have he := central_exchange m (x i) (x j) hle (by omega) hc
  push_cast at hp
  rw [Int.ofNat_sub (by omega : 1≤x j)] at hp
  norm_num at hp
  have hEq : f m (x i) + f m (x j) = f m (↑(x i)+1)+f m (↑(x j)-1) := by omega
  have hsq := hp.2 hEq
  nlinarith only [hsq,show (x j:ℤ)≤x i by omega]

lemma tail_pair_close {m a : ℕ} {x : I→ℕ} (hx : optimal m a x)
    {i j : I} (hij : i ≠ j) (hle : x i≤x j)
    (hlo : 2*x j≤m) (hc : ¬ central m (x j)) : x j≤x i+1 := by
  by_contra hn
  have hp := (optimal_pair hx hij (u:=x i+1) (v:=x j-1) (by omega) (by omega) (by omega)).1
  have he := tail_exchange m (x i) (x j) (by omega) (by omega) hc
  push_cast at hp
  rw [Int.ofNat_sub (by omega : 1≤x j)] at hp
  norm_num at hp
  omega
end Update
end SparsePartition
