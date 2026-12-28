import LovaszFourGenericLowReduction

namespace LovaszMin.FourGenericRootReduction
open Classical BasisCatalog FourSmallGeneral FourGenericLowReduction
noncomputable section

/-- Every vertex either belongs to the actual deletion root set or is high.
This counts distinct roots, including repeated deletion tests. -/
theorem nonroot_high_lower {n : Nat} (g : Graph n) (q : Fin 4 → Fin n)
    (hhigh : ∀ v,(∀ i,v≠q i) → 3≤degree g v) :
    n ≤ (High g).card + (RootSet q).card := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ High g ∪ RootSet q := by
    intro v hv
    by_cases hR : v∈RootSet q
    · exact Finset.mem_union.mpr (Or.inr hR)
    · have hu : ∀ i,v≠q i := by
        intro i he
        exact hR (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he.symm⟩)
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hv,hhigh v hu⟩))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa using hc

/-- Compress repeated tests to one copy of each actual root; original
admissibility and edge-minimality are preserved in both root indexing directions. -/
theorem compress_deletions {n : Nat} {g : Graph n} {q : Fin 4 → Fin n}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q)) :
    ∃ r : Fin (RootSet q).card → Fin n,
      Function.Injective r ∧
      (∀ v, v∈RootSet q ↔ ∃ i,r i=v) ∧
      AdmissibleT g (some∘r) ∧ MinimalT g (some∘r) := by
  let R := RootSet q
  let E : Fin R.card ≃ {v : Fin n // v∈R} :=
    (finCongr (by simp : R.card=Fintype.card {v : Fin n // v∈R})).trans
      (Fintype.equivFin {v : Fin n // v∈R}).symm
  let r := fun i=> (E i).val
  have hR (v : Fin n) : v∈R ↔ ∃ i,r i=v := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := E.surjective ⟨v,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (E i).property
  refine ⟨r,fun i j he=>E.injective (Subtype.ext he),hR,?_,?_⟩
  · intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (E i).property
    simpa [r,hj] using ha j
  · intro a b he
    obtain ⟨i,hi⟩ := hm a b he
    have hmem : q i∈R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := (hR (q i)).mp hmem
    exact ⟨j,by simpa [Function.comp_def,hj] using hi⟩

/-- Already verified three-root reduced core theorem applied only in
the new no-low-nonroot setting, which supplies its exact hypotheses. -/
theorem three_root_no_low_high_bound {n : Nat} (g : Graph n)
    (r : Fin 3→Fin n) (hr : Function.Injective r)
    (ha : AdmissibleT g (some∘r)) (hm : MinimalT g (some∘r))
    (hhigh : ∀ v,NonRoot r v→3≤degree g v) :
    (High g).card ≤ 3 := by
  have hno : NoFreeK2 g r := by
    intro v w hv hw hleaf hleaf'
    have h := hhigh v hv
    have hl := degree_of_leaf hleaf
    omega
  have hind : IndependentU g r := by
    intro v w hv hw he
    rcases hv with ⟨hv,a,b,hab⟩
    have h := hhigh v hv
    have hl := FourGenericContractionDegree.mid_degree_generic hab
    omega
  let ms := fun i=>Classical.choose (ha i)
  let D : ReducedInput g r :=
    ⟨hr,hm,ms,fun i=>Classical.choose_spec (ha i),hno,hind⟩
  have hret (v : Fin n) (hv : v∈High g) : CoreRetained g r v := by
    have hdeg := (Finset.mem_filter.mp hv).2
    constructor
    · rintro ⟨_,a,b,hab⟩
      have hl := FourGenericContractionDegree.mid_degree_generic hab
      omega
    · rintro ⟨i,he,w,hleaf⟩
      have hl := degree_of_leaf hleaf
      rw [he] at hdeg
      omega
  let f : {v : Fin n // v∈High g}→RetainedVertex g r :=
    fun v=>⟨v.val,hret v.val v.property⟩
  have hfin := Fintype.card_le_of_injective f
    (fun a b h=>Subtype.ext (congrArg (fun v : RetainedVertex g r => v.val) h))
  have hC : Fintype.card (RetainedVertex g r)≤3 := by
    rcases core_exact_dichotomy D with h|⟨h,_⟩ <;> omega
  have hi : (High g).card≤Fintype.card (RetainedVertex g r) := by simpa using hfin
  omega

/-- Once every nonroot is high, a graph of order at least seven with four
tests must really have four distinct roots. No unformalized repeated-root
bound from the paper is assumed. -/
theorem four_distinct_of_no_low {n : Nat} (g : Graph n) (q : Fin 4→Fin n)
    (hn : 7≤n) (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (hhigh : ∀ v,(∀ i,v≠q i)→3≤degree g v) : Function.Injective q := by
  intro i j he
  by_contra hne
  have hcardle := rootset_card_lt_of_repeat hne he
  have hL := nonroot_high_lower g q hhigh
  have hcard : (RootSet q).card=3 := by
    by_contra hc
    have hle : (RootSet q).card≤2 := by omega
    have hnone (v : Fin n) : ¬ 3≤degree g v := by
      have hb := degree_le_rootset ha hm v
      omega
    have hu : (High g) = ∅ := by
      ext v
      simp [High,hnone]
    rw [hu] at hL
    simp at hL
    omega
  obtain ⟨r0,hr0,hrset,hra,hrm⟩ := compress_deletions ha hm
  let e := finCongr hcard
  let r : Fin 3→Fin n := r0 ∘ e.symm
  have hri : Function.Injective r := hr0.comp e.symm.injective
  have ha' : AdmissibleT g (some∘r) := fun k=>hra (e.symm k)
  have hm' : MinimalT g (some∘r) := by
    intro a b h
    obtain ⟨k,hk⟩ := hrm a b h
    exact ⟨e k,by simpa [r] using hk⟩
  have hhi : ∀ v,NonRoot r v→3≤degree g v := by
    intro v hv
    apply hhigh v
    intro k he'
    have hrk : v∈RootSet q := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,he'.symm⟩
    obtain ⟨k',hk'⟩ := (hrset v).mp hrk
    exact hv (e k') (by simpa [r] using hk'.symm)
  have hbound := three_root_no_low_high_bound g r hri ha' hm' hhi
  omega

#print axioms nonroot_high_lower
#print axioms compress_deletions
#print axioms three_root_no_low_high_bound
#print axioms four_distinct_of_no_low
end
end LovaszMin.FourGenericRootReduction
