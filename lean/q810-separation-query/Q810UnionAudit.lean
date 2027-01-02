import Q810UnionTransport
import Q810CrossCountAudit

namespace Q810
open SimpleGraph

theorem distance_self (G : SimpleGraph V) [LinearOrder V] [Fintype V] :
    distance G G = 0 := by
  classical
  have h : mismatches G G = ∅ := by
    ext q
    simp
  rw [distance,h,Finset.card_empty]

abbrev Edge01 : SimpleGraph (Fin 3) := SimpleGraph.edge 0 1
abbrev Edge02 : SimpleGraph (Fin 3) := SimpleGraph.edge 0 2

theorem edge01_noCross : NoCross Edge01 part3 := by
  intro u v _ hv h
  rcases ((SimpleGraph.edge_adj (0 : Fin 3) 1 u v).mp h).1 with he | he
  · exact hv (he.2.symm ▸ (by decide : (1 : Fin 3) ∈ part3))
  · exact hv (he.2.symm ▸ (by decide : (0 : Fin 3) ∈ part3))

theorem bot3_noCross : NoCross Bot3 part3 := by
  intro u v hu hv h
  exact h

def shoreZero : Part part3 := ⟨0,by decide⟩
def shoreOne : Part part3 := ⟨1,by decide⟩

theorem shore_two (x : Part part3) : x = shoreZero ∨ x = shoreOne := by
  have h : x.val = 0 ∨ x.val = 1 := by simpa [part3] using x.property
  exact h.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e))

theorem shore_ne : shoreZero ≠ shoreOne :=
  fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val h)

theorem edge01_inside_top : Edge01.induce (part3 : Set (Fin 3)) = ⊤ := by
  ext x y
  change Edge01.Adj x.val y.val ↔ x ≠ y
  constructor
  · intro h e
    exact h.ne (congrArg Subtype.val e)
  · intro h
    rcases shore_two x with rfl | rfl <;> rcases shore_two y with rfl | rfl
    · exact False.elim (h rfl)
    · exact (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩
    · exact (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩
    · exact False.elim (h rfl)

theorem bot3_inside_deleted_top :
    Bot3.induce (part3 : Set (Fin 3)) =
      (⊤ : SimpleGraph (Part part3)) \ SimpleGraph.edge shoreZero shoreOne := by
  ext x y
  change False ↔ ((⊤ : SimpleGraph (Part part3)) \ SimpleGraph.edge shoreZero shoreOne).Adj x y
  constructor
  · exact False.elim
  · intro h
    obtain ⟨ha,hn⟩ := (SimpleGraph.sdiff_adj _ _ _ _).mp h
    rcases shore_two x with rfl | rfl <;> rcases shore_two y with rfl | rfl
    · exact ha.ne rfl
    · exact hn ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,shore_ne⟩)
    · exact hn ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,shore_ne.symm⟩)
    · exact ha.ne rfl

theorem edge01_outside_same :
    Edge01.induce (opposite part3 : Set (Fin 3)) = Bot3.induce (opposite part3 : Set (Fin 3)) := by
  ext x y
  change Edge01.Adj x.val y.val ↔ False
  constructor
  · intro h
    have hx := (mem_opposite part3 x.val).mp x.property
    rcases ((SimpleGraph.edge_adj (0 : Fin 3) 1 x.val y.val).mp h).1 with he | he
    · exact hx (he.1.symm ▸ (by decide : (0 : Fin 3) ∈ part3))
    · exact hx (he.1.symm ▸ (by decide : (1 : Fin 3) ∈ part3))
  · exact False.elim

theorem opposite_part3_card : (opposite part3).card = 1 := by
  unfold opposite
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] <;> decide

theorem union3_distance_two : distance Edge01 Bot3 = 2 := by
  have hchild : distance (Edge01.induce (part3 : Set (Fin 3))) (Bot3.induce (part3 : Set (Fin 3))) = 1 := by
    rw [edge01_inside_top,bot3_inside_deleted_top]
    exact top_cross_delete_one ({shoreZero} : Finset (Part part3)) shoreZero shoreOne
      (Finset.mem_singleton.mpr rfl) (fun h => shore_ne.symm (Finset.mem_singleton.mp h))
  have hout : distance (Edge01.induce (opposite part3 : Set (Fin 3)))
      (Bot3.induce (opposite part3 : Set (Fin 3))) = 0 := by
    rw [edge01_outside_same]
    exact distance_self _
  rw [union_distance_exact Edge01 Bot3 part3 edge01_noCross bot3_noCross,
    hchild,hout,opposite_part3_card] <;> simp

theorem edge02_inside_same :
    Edge02.induce (part3 : Set (Fin 3)) = Bot3.induce (part3 : Set (Fin 3)) := by
  ext x y
  change Edge02.Adj x.val y.val ↔ False
  constructor
  · intro h
    rcases ((SimpleGraph.edge_adj (0 : Fin 3) 2 x.val y.val).mp h).1 with he | he
    · exact (by decide : (2 : Fin 3) ∉ part3) (he.2 ▸ y.property)
    · exact (by decide : (2 : Fin 3) ∉ part3) (he.1 ▸ x.property)
  · exact False.elim

theorem edge02_outside_same :
    Edge02.induce (opposite part3 : Set (Fin 3)) = Bot3.induce (opposite part3 : Set (Fin 3)) := by
  ext x y
  change Edge02.Adj x.val y.val ↔ False
  constructor
  · intro h
    rcases ((SimpleGraph.edge_adj (0 : Fin 3) 2 x.val y.val).mp h).1 with he | he
    · exact ((mem_opposite part3 x.val).mp x.property) (he.1.symm ▸ (by decide : (0 : Fin 3) ∈ part3))
    · exact ((mem_opposite part3 y.val).mp y.property) (he.2.symm ▸ (by decide : (0 : Fin 3) ∈ part3))
  · exact False.elim

theorem cross_added_pos : 0 < distance Bot3 Edge02 := by
  apply distance_pos_of_ne
  intro he
  have h : Edge02.Adj 0 2 :=
    (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩
  exact (he.symm ▸ h : Bot3.Adj 0 2)

theorem cross_added_formula_zero :
    distance (Bot3.induce (part3 : Set (Fin 3))) (Edge02.induce (part3 : Set (Fin 3))) *
        2 ^ (opposite part3).card +
      distance (Bot3.induce (opposite part3 : Set (Fin 3))) (Edge02.induce (opposite part3 : Set (Fin 3))) *
        2 ^ part3.card = 0 := by
  rw [edge02_inside_same,edge02_outside_same,
    distance_self (Bot3.induce (part3 : Set (Fin 3))),
    distance_self (Bot3.induce (opposite part3 : Set (Fin 3)))] <;> simp

end Q810

-- #print axioms Q810.noCross_opposite
-- #print axioms Q810.adj_noCross_same
-- #print axioms Q810.reachable_noCross_same
-- #print axioms Q810.connected_noCross_retain
-- #print axioms Q810.mismatch_noCross_same
-- #print axioms Q810.padRaised_left_in
-- #print axioms Q810.padRaised_right_in
-- #print axioms Q810.padRaised_inside
-- #print axioms Q810.padRaised_outside
-- #print axioms Q810.padRaised_connect
-- #print axioms Q810.padRaised_injOn
-- #print axioms Q810.padRaised_exists
-- #print axioms Q810.mismatch_left_product
-- #print axioms Q810.mismatch_left_count
-- #print axioms Q810.opposite_opposite
-- #print axioms Q810.union_distance_exact
-- #print axioms Q810.distance_self
-- #print axioms Q810.edge01_noCross
-- #print axioms Q810.bot3_noCross
-- #print axioms Q810.shore_two
-- #print axioms Q810.shore_ne
-- #print axioms Q810.edge01_inside_top
-- #print axioms Q810.bot3_inside_deleted_top
-- #print axioms Q810.edge01_outside_same
-- #print axioms Q810.opposite_part3_card
-- #print axioms Q810.union3_distance_two
-- #print axioms Q810.edge02_inside_same
-- #print axioms Q810.edge02_outside_same
-- #print axioms Q810.cross_added_pos
-- #print axioms Q810.cross_added_formula_zero
