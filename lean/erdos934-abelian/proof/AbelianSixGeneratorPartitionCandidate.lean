/-
Erdos #934 -- canonical decomposition of an arbitrary inverse-closed
finite connection set. UNCOMPILED candidate. The key is the injective
native finite enumeration used only to choose one sign of each pair.
No arbitrary quotient or graph search is performed.
-/
import AbelianSixWinnerIsoCandidate

namespace Erdos934.AbelianSix
section Partition
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def positiveReps (S : Finset G) (key : G → ℕ) : Finset G :=
  S.filter (fun x => key x < key (-x))

def involReps (S : Finset G) : Finset G :=
  S.filter (fun x => x = -x)

def negativeReps (S : Finset G) (key : G → ℕ) : Finset G :=
  (positiveReps S key).image Neg.neg

theorem sign_partition (S : Finset G) (key : G → ℕ)
    (hinj : Function.Injective key) (hneg : ∀ x ∈ S, -x ∈ S) :
    positiveReps S key ∪ negativeReps S key ∪ involReps S = S := by
  ext x
  simp only [Finset.mem_union, positiveReps, negativeReps, involReps,
    Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ((⟨hx,_⟩ | ⟨y,⟨hy,_⟩,rfl⟩) | ⟨hx,_⟩)
    · exact hx
    · exact hneg _ hy
    · exact hx
  · intro hx
    rcases lt_trichotomy (key x) (key (-x)) with h | h | h
    · exact Or.inl (Or.inl ⟨hx,h⟩)
    · exact Or.inr ⟨hx,hinj h⟩
    · exact Or.inl (Or.inr ⟨-x,⟨hneg _ hx,by simpa using h⟩,neg_neg x⟩)

theorem sign_pos_neg_disjoint (S : Finset G) (key : G → ℕ) :
    Disjoint (positiveReps S key) (negativeReps S key) := by
  apply Finset.disjoint_left.mpr
  intro x hp hm
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hm
  have h₁ := (Finset.mem_filter.mp hp).2
  have h₂ := (Finset.mem_filter.mp hy).2
  rw [neg_neg] at h₁
  omega

theorem sign_pos_invol_disjoint (S : Finset G) (key : G → ℕ) :
    Disjoint (positiveReps S key) (involReps S) := by
  apply Finset.disjoint_left.mpr
  intro x hp hi
  have h₁ := (Finset.mem_filter.mp hp).2
  have h₂ := (Finset.mem_filter.mp hi).2
  exact (lt_irrefl (key x)) (by rw [← h₂] at h₁; exact h₁)

theorem sign_neg_invol_disjoint (S : Finset G) (key : G → ℕ) :
    Disjoint (negativeReps S key) (involReps S) := by
  apply Finset.disjoint_left.mpr
  intro x hn hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hn
  have h₁ := (Finset.mem_filter.mp hy).2
  have h₂ := (Finset.mem_filter.mp hi).2
  rw [neg_neg] at h₂
  exact lt_irrefl (key y) (by rw [h₂] at h₁; exact h₁)

theorem sign_partition_card (S : Finset G) (key : G → ℕ)
    (hinj : Function.Injective key) (hneg : ∀ x ∈ S, -x ∈ S) :
    2*(positiveReps S key).card + (involReps S).card = S.card := by
  have hcardNeg : (negativeReps S key).card = (positiveReps S key).card :=
    Finset.card_image_of_injective _ neg_injective
  have hinvDisj : Disjoint (positiveReps S key ∪ negativeReps S key) (involReps S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    rcases Finset.mem_union.mp hx with hp | hn
    · exact Finset.disjoint_left.mp (sign_pos_invol_disjoint S key) hp hi
    · exact Finset.disjoint_left.mp (sign_neg_invol_disjoint S key) hn hi
  calc
    _ = (positiveReps S key).card + (negativeReps S key).card + (involReps S).card := by omega
    _ = (positiveReps S key ∪ negativeReps S key).card + (involReps S).card := by
      rw [Finset.card_union_of_disjoint (sign_pos_neg_disjoint S key)]
    _ = (positiveReps S key ∪ negativeReps S key ∪ involReps S).card :=
      (Finset.card_union_of_disjoint hinvDisj).symm
    _ = S.card := by rw [sign_partition S key hinj hneg]

/-- Use the original finite set's subtype and existing Fintype equivalence,
    not a potentially incomplete enumeration of its elements. -/
noncomputable def finsetIndexEquiv (T : Finset G) : ↥T ≃ Fin T.card :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def finsetIndex (T : Finset G) : Fin T.card → G :=
  fun i => ((finsetIndexEquiv T).symm i).val

theorem index_mem (T : Finset G) (i : Fin T.card) :
    finsetIndex T i ∈ T := ((finsetIndexEquiv T).symm i).property

theorem index_inj (T : Finset G) : Function.Injective (finsetIndex T) := by
  intro i j hij
  apply (finsetIndexEquiv T).symm.injective
  exact Subtype.ext hij

theorem index_surj_mem (T : Finset G) {x : G} (hx : x ∈ T) :
    ∃ i, finsetIndex T i = x := by
  refine ⟨finsetIndexEquiv T ⟨x,hx⟩,?_⟩
  simp [finsetIndex]

/-- Exact finite-coordinate image equality.  The two representatives
    are derived from the same partition object used for the cardinality. -/
theorem represented_index_partition (S : Finset G) (key : G → ℕ)
    (hinj : Function.Injective key) (hneg : ∀ x ∈ S, -x ∈ S) :
    representedGenerators (finsetIndex (positiveReps S key))
      (finsetIndex (involReps S)) = S := by
  calc
    _ = positiveReps S key ∪ negativeReps S key ∪ involReps S := by
      ext x
      simp only [representedGenerators, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        negativeReps, Finset.mem_image]
      constructor
      · rintro (⟨i,rfl|rfl⟩ | ⟨j,rfl⟩)
        · exact Or.inl (Or.inl (index_mem _ i))
        · exact Or.inl (Or.inr ⟨_,index_mem _ i,rfl⟩)
        · exact Or.inr (index_mem _ j)
      · rintro ((hx | ⟨y,hy,rfl⟩) | hx)
        · obtain ⟨i,rfl⟩ := index_surj_mem _ hx
          exact Or.inl ⟨i,Or.inl rfl⟩
        · obtain ⟨i,rfl⟩ := index_surj_mem _ hy
          exact Or.inl ⟨i,Or.inr rfl⟩
        · obtain ⟨j,rfl⟩ := index_surj_mem _ hx
          exact Or.inr ⟨j,rfl⟩
    _ = S := sign_partition S key hinj hneg

/-- This is the representation theorem that eliminates the remaining
    assumption that a symmetric finite set has been supplied already
    grouped into inverse pairs. It preserves distinct pairs explicitly. -/
theorem represented_symmetric_set [Fintype G] (S : Finset G)
    (hneg : ∀ x ∈ S, -x ∈ S) :
    ∃ p r : ℕ, ∃ g : Fin p → G, ∃ h : Fin r → G,
      2*p+r = S.card ∧
      (∀ j, h j = -(h j)) ∧
      (∀ i, g i ≠ -(g i)) ∧
      (∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ -(g j)) ∧
      representedGenerators g h = S := by
  classical
  let key : G → ℕ := fun x => (Fintype.equivFin G x).val
  have hinj : Function.Injective key := by
    intro x y he
    exact (Fintype.equivFin G).injective (Fin.ext he)
  let P := positiveReps S key
  let R := involReps S
  let g := finsetIndex P
  let h := finsetIndex R
  refine ⟨P.card,R.card,g,h,sign_partition_card S key hinj hneg,?_,?_,?_,
    represented_index_partition S key hinj hneg⟩
  · intro j; exact (Finset.mem_filter.mp (index_mem R j)).2
  · intro i he
    have hp := (Finset.mem_filter.mp (index_mem P i)).2
    exact lt_irrefl (key (g i)) (by rw [← he] at hp; exact hp)
  · intro i j hij
    refine ⟨fun he => hij (index_inj P he),?_⟩
    intro he
    have hi := (Finset.mem_filter.mp (index_mem P i)).2
    have hj := (Finset.mem_filter.mp (index_mem P j)).2
    change key (g i) < key (-(g i)) at hi
    change key (g j) < key (-(g j)) at hj
    rw [he,neg_neg] at hi
    omega

end Partition

#print axioms sign_partition_card
#print axioms represented_index_partition
#print axioms represented_symmetric_set
end Erdos934.AbelianSix
