import ProfileStrictQuotaDelta
import ProfileCostOnlyMinimal

namespace SparsePartition.RealPower
noncomputable section
variable {I : Type*} [Fintype I]

/-- Every choice of a largest low entry leaves a tail of diameter at most one.
    No secondary optimization of squares is assumed. -/
theorem costOnly_low_tail_after_max [DecidableEq I] {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : costOnlyMinimal m a p x) (hl : lowForm m x)
    {j i l : I} (hj : j∈lowSet m x) (hi : i∈(lowSet m x).erase j)
    (hll : l∈(lowSet m x).erase j)
    (hmax : ∀ t∈lowSet m x, x t≤x j) : x l≤x i+1 := by
  classical
  by_contra! hgap
  have hil : i≠l := by rintro rfl; omega
  have hv := hmax l (Finset.mem_erase.mp hll).2
  have hz := (hl j).resolve_left (mem_lowSet.mp hj)
  have hin := costOnly_pair hx hil (u:=x i+1) (v:=x l-1)
    (by omega) (by omega) (by omega)
  have hout := costOnly_pair hx (Finset.mem_erase.mp hll).1 (u:=x l-1) (v:=x j+1)
    (by omega) (by omega) (by omega)
  exact ordinary_forbid_three_low hp hm (by omega : x i+2≤x l) hv hz
    (by simpa only [Nat.cast_add,Nat.cast_one] using hin)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hout)

theorem costOnly_one_exception_low [DecidableEq I] {m a : ℕ} {p : ℝ} {x : I→ℕ}
    (hm : 0<m) (hp : 1≤p) (hx : costOnlyMinimal m a p x) (hl : lowForm m x) :
    (lowSet m x).card=0 ∨
      ∃ j∈lowSet m x, (∀ t∈lowSet m x, x t≤x j) ∧
        ∀ i∈(lowSet m x).erase j, ∀ l∈(lowSet m x).erase j, x l≤x i+1 := by
  classical
  rcases (lowSet m x).eq_empty_or_nonempty with h|h
  · left; simp [h]
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (lowSet m x) x h
    exact Or.inr ⟨j,hj,hmax,fun i hi l hl' =>
      costOnly_low_tail_after_max hm hp hx hl hj hi hl' hmax⟩

#print axioms costOnly_low_tail_after_max
#print axioms costOnly_one_exception_low
end
end SparsePartition.RealPower
