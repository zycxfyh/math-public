import LovaszFourGenericHierarchy
import LovaszSevenStrongBound
import LovaszElevenFinal
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction FourGenericHierarchy
noncomputable section

variable {n : Nat} {g : Graph n} {q : Fin 4 → Fin n} {u a b : Fin n}

theorem degree_cap (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q)) (v : Fin n) :
    degree g v ≤ 4 := by
  have h := degree_le_rootset ha hm v
  have hc : (RootSet q).card ≤ 4 := Finset.card_image_le.trans (by simp)
  omega

theorem root_cap (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q)) {v : Fin n}
    (hv : v ∈ RootSet q) : degree g v ≤ 3 := by
  have h := root_degree_le_rootset_pred ha hm v hv
  have hc : (RootSet q).card ≤ 4 := Finset.card_image_le.trans (by simp)
  omega

theorem native_caps {V : Type*} [Fintype V] (K : SimpleGraph V) (z : Fin 4 → V)
    (ha : ∀ i, NativePerfect K {z i})
    (hm : ∀ x y, K.Adj x y → ∃ i, ¬ NativePerfect (nativeRemove K x y) {z i}) :
    (∀ w, K.degree w ≤ 4) ∧ (∀ i, K.degree (z i) ≤ 3) := by
  let e := Fintype.equivFin V
  let r := e ∘ z
  have hd : ∀ (i : Fin 4) (v : V), v ∈ ({z i}:Finset V) ↔ marksQ r i = some (e v) := by
    intro i v
    simp [marksQ,r,eq_comm]
  have hag : AdmissibleT (encode e K) (marksQ r) := fun i =>
    (pairing_transport e K {z i} _ (hd i)).mp (ha i)
  have hmg : MinimalT (encode e K) (marksQ r) := by
    intro x y he
    obtain ⟨i,hi⟩ := hm (e.symm x) (e.symm y) ((encode_adj e K x y).mp he)
    refine ⟨i,fun hp=>hi ((pairing_transport e (nativeRemove K (e.symm x) (e.symm y))
      {z i} _ (hd i)).mpr (by simpa [encode_remove] using hp))⟩
  have deg (w : V) : degree (encode e K) (e w) = K.degree w := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e K w
  constructor
  · intro w
    rw [←deg]
    exact degree_cap hag hmg _
  · intro i
    rw [←deg]
    apply root_cap hag hmg
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩

theorem degree_pos_edge {v w : Fin n} (h : g.adj v w = true) : 1 ≤ degree g v := by
  rw [FourSmall.degree_eq_filter_card]
  exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem low_leaf_marked (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (h : degree g a = 1) : a ∈ RootSet q := by
  by_contra hn
  have hau : g.adj a u=true := adj_symm ((P.mid.2 a).mpr (Or.inl rfl))
  have hleaf : Leaf g a u := by
    intro x
    constructor
    · intro he
      have hsub : ({u,x}:Finset (Fin n)) ⊆ Finset.univ.filter (fun w=>g.adj a w=true) := by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl <;> simp [hau,he]
      have hc := Finset.card_le_card hsub
      rw [←FourSmall.degree_eq_filter_card,h] at hc
      by_contra hn'
      rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hn'),Finset.card_singleton] at hc
      omega
    · intro hx
      simpa [hx] using hau
  have hu : UnmarkedQ q a := fun i h => hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  obtain ⟨_,hlu⟩ := unmarked_leaf_is_isolated ha hm hu hleaf
  have e := degree_of_leaf hlu
  have hb := (hlu b).mp ((P.mid.2 b).mpr (Or.inr rfl))
  exact P.ab hb.symm

theorem low_leaf_marked_b (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (h : degree g b = 1) : b ∈ RootSet q := by
  let Q : CleanMid g q u b a := ⟨P.hu,⟨P.ab.symm,fun x=> (P.mid.2 x).trans or_comm⟩,
    fun h=>P.noAB (adj_symm h),fun x hx hb ha=>P.noCommon x hx ha hb⟩
  exact low_leaf_marked ha hm Q h

theorem projected_marked_iff (P : CleanMid g q u a b) :
    (∃ i, projectedRoot P i = fuseRep P.au P.ab) ↔
      (a ∈ RootSet q ∨ b ∈ RootSet q) := by
  constructor
  · rintro ⟨i,hi⟩
    rcases (project_eq_rep_iff _ _ _).mp hi with h|h
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  · rintro (h|h) <;> obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    · exact ⟨i,(project_eq_rep_iff _ _ _).mpr (Or.inl hi)⟩
    · exact ⟨i,(project_eq_rep_iff _ _ _).mpr (Or.inr hi)⟩

/-- Every loss-one contraction is an arm or a split, in the real quotient. -/
theorem loss_one_types (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (hloss : (fusedHigh P).card < (High g).card) :
    ((degree g a=3 ∧ degree g b=1 ∧ b∈RootSet q) ∨
     (degree g b=3 ∧ degree g a=1 ∧ a∈RootSet q)) ∨
      (degree g a=3 ∧ degree g b=3 ∧ a∉RootSet q ∧ b∉RootSet q) := by
  have ca := degree_cap ha hm a
  have cb := degree_cap ha hm b
  have pa := degree_pos_edge (adj_symm ((P.mid.2 a).mpr (Or.inl rfl)))
  have pb := degree_pos_edge (adj_symm ((P.mid.2 b).mpr (Or.inr rfl)))
  have hsum := representative_degree_exact P
  have caps := native_caps (fusedGraph g P.au P.ab) (projectedRoot P)
    (fun i=>fused_matching_forward P i (ha i)) (fused_minimal P hm)
  have caprep := caps.1 (fuseRep P.au P.ab)
  have split := high_split P
  have count := exterior_high_count P
  by_cases ah : 3≤degree g a <;> by_cases bh : 3≤degree g b
  · have ea : degree g a=3 := by omega
    have eb : degree g b=3 := by omega
    have hna : a∉RootSet q := by
      intro h
      obtain ⟨i,hi⟩ := (projected_marked_iff P).mpr (Or.inl h)
      have c := caps.2 i
      rw [hi] at c
      omega
    have hnb : b∉RootSet q := by
      intro h
      obtain ⟨i,hi⟩ := (projected_marked_iff P).mpr (Or.inr h)
      have c := caps.2 i
      rw [hi] at c
      omega
    exact Or.inr ⟨ea,eb,hna,hnb⟩
  · have hr : (fusedGraph g P.au P.ab).degree (fuseRep P.au P.ab) < 3 := by
      by_contra! hh
      have hmore := exterior_high_plus_rep P hh
      simp [ah,bh] at split
      omega
    have ea : degree g a=3 := by omega
    have eb : degree g b=1 := by omega
    exact Or.inl (Or.inl ⟨ea,eb,low_leaf_marked_b ha hm P eb⟩)
  · have hr : (fusedGraph g P.au P.ab).degree (fuseRep P.au P.ab) < 3 := by
      by_contra! hh
      have hmore := exterior_high_plus_rep P hh
      simp [ah,bh] at split
      omega
    have ea : degree g a=1 := by omega
    have eb : degree g b=3 := by omega
    exact Or.inl (Or.inr ⟨eb,ea,low_leaf_marked ha hm P ea⟩)
  · simp [ah,bh] at split
    omega

#print axioms degree_cap
#print axioms native_caps
#print axioms low_leaf_marked
#print axioms projected_marked_iff
#print axioms loss_one_types
end
end LovaszMin.ExactFiveGrowth
