import LovaszExactFiveOriginalFinal
namespace LovaszMin.OrderedRoot
open Classical FourSmallGeneral ExactFiveGrowth
noncomputable section

theorem root_degree (C:Config) (i:Fin 4) :
    modelDegree C (rootRole C i) = if C.arm i then 1 else 2 := by
  cases he:C.arm i <;> simp [rootRole,he,modelDegree,tip,outer]

theorem tip_neighbor (C:Config) (i:Fin 4) (h:C.arm i=true) (s:Slot) :
    ModelEdge C (tip i) s ↔ s=middle i := by
  rcases s with j|⟨j,k⟩
  · simp [ModelEdge,directed,tip,middle]
  · by_cases hj:j=i
    · subst j
      simp [ModelEdge,directed,tip,middle,h]
    · simp [ModelEdge,directed,tip,middle,hj,Ne.symm hj]

theorem mid_neighbors (C:Config) (i:Fin 4) (h:C.arm i=true) (s:Slot) :
    ModelEdge C (middle i) s ↔ s=outer i∨s=tip i := by
  rcases s with j|⟨j,k⟩
  · simp [ModelEdge,directed,middle,outer,tip]
  · by_cases hj:j=i
    · subst j
      simp [ModelEdge,directed,middle,outer,tip,h,or_comm]
    · simp [ModelEdge,directed,middle,outer,tip,hj,Ne.symm hj]

theorem outer_pair (C:Config) (i j:Fin 4) :
    ModelEdge C (outer i) (outer j) ↔ C.pair i=j := by
  have h : C.pair j=i ↔ C.pair i=j := by
    constructor <;> intro h
    · simpa [h] using C.pair_inv j
    · simpa [h] using C.pair_inv i
  simp [ModelEdge,directed,outer,h]

theorem exterior_neighbor (C:Config) (i:Fin 4) (s:Slot) (h : ∀ j,s≠outer j) :
    ModelEdge C (outer i) s ↔ s=center (centerRole C i) ∨ (C.arm i=true∧s=middle i) := by
  rcases s with j|⟨j,k⟩
  · simp [ModelEdge,directed,outer,middle,center]
  · have hk:k≠0 := fun he=>h j (by simp [outer,he])
    by_cases hj:j=i
    · subst j
      simp [ModelEdge,directed,outer,middle,center,hk]
    · simp [ModelEdge,directed,outer,middle,center,hk,hj,Ne.symm hj]

theorem common_slot_iff (C:Config) (hs:C.split=true) (i j:Fin 4) (hne:i≠j) :
    (∃ s:Slot,Active C s ∧ (∀ l,s≠outer l) ∧ ModelEdge C (outer i) s ∧ ModelEdge C (outer j) s) ↔
      C.side i=C.side j := by
  constructor
  · rintro ⟨s,_,hn,e1,e2⟩
    rcases (exterior_neighbor C i s hn).mp e1 with h|⟨_,h⟩ <;>
      rcases (exterior_neighbor C j s hn).mp e2 with h'|⟨_,h'⟩
    · have he := h.symm.trans h'
      cases hi:C.side i <;> cases hj:C.side j <;>
        simp [center,centerRole,hs,hi,hj] at he ⊢
    · have he := h.symm.trans h';simp [center,middle] at he
    · have he := h.symm.trans h';simp [center,middle] at he
    · have he := h.symm.trans h'
      exact False.elim (hne (by simpa [middle] using he))
  · intro h
    let s := center (centerRole C i)
    have hn : ∀ l,s≠outer l := by intro l;simp [s,center,outer]
    refine ⟨s,Or.inr hs,hn,(exterior_neighbor C i s hn).mpr (Or.inl rfl),?_⟩
    exact (exterior_neighbor C j s hn).mpr (Or.inl (by simp [s,centerRole,h]))

#print axioms root_degree
#print axioms tip_neighbor
#print axioms mid_neighbors
#print axioms outer_pair
#print axioms common_slot_iff
end
end LovaszMin.OrderedRoot
