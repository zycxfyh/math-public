-- Candidate qualification input: candidate. Optimal numerical cover cost for terminal states.
import P060CoverBudget
open scoped BigOperators
open Finset
namespace P060

abbrev Column := ℕ ⊕ (ℕ×ℕ)

def staircase (s i : ℕ) : Finset Column :=
  if i+1 < s then (range (i+1)).image Sum.inl
  else (range s).image (fun j => Sum.inr (i,j))

def diagonal (s i : ℕ) : Column :=
  if i+1 < s then .inl i else .inr (i,0)

lemma staircase_card (s i : ℕ) :
    (staircase s i).card = min (i+1) s := by
  unfold staircase
  split
  · rw [card_image_of_injective _ (fun _ _ e => Sum.inl.inj e),card_range]
    omega
  · rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd (Sum.inr.inj e)),card_range]
    omega

lemma staircase_chain (s r : ℕ) :
    LowChain (range r) (staircase s) s := by
  intro i hi j hj h1 h2
  rw [staircase_card] at h1 h2
  have hi : i+1 < s := by omega
  have hj : j+1 < s := by omega
  simp only [staircase,if_pos hi,if_pos hj]
  rcases le_total i j with h|h
  · exact Or.inl (image_subset_image (by intro x hx; simp only [mem_range] at hx ⊢; omega))
  · exact Or.inr (image_subset_image (by intro x hx; simp only [mem_range] at hx ⊢; omega))

lemma diagonal_mem {s : ℕ} (hs : s>0) (i : ℕ) :
    diagonal s i ∈ staircase s i := by
  unfold diagonal staircase
  by_cases h : i+1 < s
  · rw [if_pos h,if_pos h]
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  · rw [if_neg h,if_neg h]
    exact mem_image.mpr ⟨0,mem_range.mpr hs,rfl⟩

lemma diagonal_inj (s : ℕ) : Function.Injective (diagonal s) := by
  intro i j h
  unfold diagonal at h
  by_cases hi : i+1<s <;> by_cases hj : j+1<s <;> simp_all

lemma staircase_mass (s r : ℕ) :
    mass (range r) (staircase s) = budget s r := by
  simp only [mass,staircase_card,budget_eq_sum_min]

/-- No cover of this terminal state can use fewer than r vertices.
    Distinct incident edges (i,diagonal s i) certify the lower bound. -/
theorem staircase_cover_lower {s r : ℕ} (hs : 0<s)
    {L : Finset ℕ} {R : Finset Column}
    (h : Covers (range r) (staircase s) L R) :
    r ≤ L.card+R.card := by
  let f : ℕ → ℕ ⊕ Column := fun i =>
    if i ∈ L then .inl i else .inr (diagonal s i)
  have hinj : Function.Injective f := by
    intro i j he
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
    · simpa [f,hi,hj] using he
    · simp [f,hi,hj] at he
    · simp [f,hi,hj] at he
    · apply diagonal_inj s
      simpa [f,hi,hj] using he
  have hsub : (range r).image f ⊆ (L.image Sum.inl) ∪ (R.image Sum.inr) := by
    intro z hz
    rcases mem_image.mp hz with ⟨i,hi,rfl⟩
    by_cases hiL : i ∈ L
    · simp only [f,if_pos hiL]
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨i,hiL,rfl⟩))
    · simp only [f,if_neg hiL]
      have hiR := (h i hi (diagonal s i) (diagonal_mem hs i)).resolve_left hiL
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨diagonal s i,hiR,rfl⟩))
  calc
    r = ((range r).image f).card := by rw [card_image_of_injective _ hinj,card_range]
    _ ≤ ((L.image Sum.inl) ∪ (R.image Sum.inr)).card := card_le_card hsub
    _ ≤ (L.image Sum.inl).card+(R.image Sum.inr).card := card_union_le _ _
    _ ≤ L.card+R.card := Nat.add_le_add card_image_le card_image_le

/-- Every budget value is attained by an already-terminal finite incidence
    family, with an explicit matching of size r. When s=floor(a/2)+1 and a≥1
    each row obeys the original a cap. Unused columns are irrelevant. -/
theorem sharp_terminal_cost (s r : ℕ) (hs : 0<s) :
    LowChain (range r) (staircase s) s ∧
      (∀ i ∈ range r,(staircase s i).card ≤ s) ∧
      mass (range r) (staircase s) = budget s r ∧
      (∀ L R,Covers (range r) (staircase s) L R → r ≤ L.card+R.card) ∧
      Covers (range r) (staircase s) (range r) ∅ := by
  refine ⟨staircase_chain s r,?_,staircase_mass s r,?_,?_⟩
  · intro i _
    rw [staircase_card]
    exact min_le_right _ _
  · intro L R h
    exact staircase_cover_lower hs h
  · intro i hi w hw
    exact Or.inl hi

-- This family is realizable by a finite bipartite graph simply by deleting
-- unused columns: the finite vertex sets are range r and its biUnion of rows.
theorem finite_columns (s r : ℕ) :
    ∃ T : Finset Column, ∀ i ∈ range r, staircase s i ⊆ T := by
  refine ⟨(range r).biUnion (staircase s),?_⟩
  intro i hi w hw
  exact mem_biUnion.mpr ⟨i,hi,hw⟩

end P060
