import Q810ModularOriginal

namespace Q810.ModularChallenge
open SimpleGraph
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

/-- A two-vertex empty child is good by the accepted singleton-join/union machinery. -/
theorem good_bot_card_two (hcard : Fintype.card V = 2) : Q810.Good (⊥ : SimpleGraph V) := by
  classical
  have hp : 0 < Fintype.card V := by omega
  have hn : Nonempty V := Fintype.card_pos_iff.mp hp
  let a : V := Classical.choice hn
  let A : Finset V := {a}
  have ha : A.card = 1 := by simp [A]
  have hsplit := Q810.shore_card_split A
  have hb : (Q810.opposite A).card = 1 := by omega
  have hsA : Subsingleton (Q810.Part A) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [Q810.part_card,ha]
  have hsB : Subsingleton (Q810.Part (Q810.opposite A)) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [Q810.part_card,hb]
  have hpos : 0 < Fintype.card (Q810.Part (Q810.opposite A)) := by
    rw [Q810.part_card,hb]
    decide
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp hpos
  have hG : Q810.NoCross (⊥ : SimpleGraph V) A := fun _ _ _ _ h => h
  exact Q810.good_union _ A hG (Q810.good_subsingleton _ hsA) (Q810.good_subsingleton _ hsB)
    a b.val (by simp [A]) ((Q810.mem_opposite A b.val).mp b.property)

def p4Graph : SimpleGraph (Fin 8) := p4Quotient.comap p4Block

theorem p4_surjective : Function.Surjective p4Block := by decide

theorem p4_block_card : ∀ i : Fin 4, (blockSet p4Block i).card = 2 := by decide

theorem p4_sameQuotient : SameQuotient p4Block p4Quotient p4Graph := by
  intro x y _
  rfl

theorem p4_child_bot (i : Fin 4) :
    p4Graph.induce (blockSet p4Block i : Set (Fin 8)) = ⊥ := by
  ext x y
  change p4Quotient.Adj (p4Block x.val) (p4Block y.val) ↔ False
  rw [(mem_blockSet p4Block i x.val).mp x.property,
    (mem_blockSet p4Block i y.val).mp y.property]
  simp

theorem p4_childrenGood : childrenGood p4Block p4Graph := by
  intro i
  rw [p4_child_bot i]
  apply good_bot_card_two
  rw [Q810.part_card,p4_block_card i]

theorem p4_good : Q810.Good p4Graph :=
  allNontrivialGoal p4Block p4Quotient p4Graph ⟨0⟩ p4_surjective p4_sameQuotient
    p4_childrenGood (fun i => (p4_block_card i).ge)

theorem p4_closest : Q810.ClosestOneToggle p4Graph :=
  Q810.closest_of_D p4Graph p4_good.1 0 1 (by decide)

theorem p4_sourceNearest : SourceNearest p4Graph :=
  (originalBridgeGoal (Fin 8) p4Graph).mp p4_closest

theorem p4_induced_path :
    p4Graph.Adj 0 2 ∧ p4Graph.Adj 2 4 ∧ p4Graph.Adj 4 6 ∧
    ¬ p4Graph.Adj 0 4 ∧ ¬ p4Graph.Adj 0 6 ∧ ¬ p4Graph.Adj 2 6 := by
  simp [p4Graph,p4Quotient,p4Block,SimpleGraph.sup_adj,SimpleGraph.edge_adj]

theorem guard_edge_top : SimpleGraph.edge (0 : Fin 2) 1 = ⊤ := by
  ext x y
  change (SimpleGraph.edge (0 : Fin 2) 1).Adj x y ↔ x ≠ y
  rw [SimpleGraph.edge_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_,h⟩
    have hx : x = 0 ∨ x = 1 := by omega
    have hy : y = 0 ∨ y = 1 := by omega
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (h rfl)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact False.elim (h rfl)

theorem guard_distance :
    Q810.distance (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hd : (⊤ : SimpleGraph (Fin 2)) \ SimpleGraph.edge 0 1 = ⊥ := by
    rw [guard_edge_top]
    ext x y
    simp [SimpleGraph.sdiff_adj]
  have h := Q810.top_cross_delete_one ({0} : Finset (Fin 2)) 0 1 (by decide) (by decide)
  rw [hd] at h
  exact (Q810.dominance_distance_symm _ _).trans h

theorem guard_weighted_zero :
    weightedDistance (id : Fin 2 → Fin 2) (⊥ : SimpleGraph (Fin 2))
      (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 0 := by
  classical
  unfold weightedDistance
  apply Finset.sum_eq_zero
  intro i _
  have hs : Subsingleton (Q810.Part (blockSet (id : Fin 2 → Fin 2) i)) := by
    constructor
    intro x y
    apply Subtype.ext
    have hx := (mem_blockSet (id : Fin 2 → Fin 2) i x.val).mp x.property
    have hy := (mem_blockSet (id : Fin 2 → Fin 2) i y.val).mp y.property
    exact hx.trans hy.symm
  have he := Q810.graph_eq_subsingleton hs
    ((⊥ : SimpleGraph (Fin 2)).induce (blockSet (id : Fin 2 → Fin 2) i : Set (Fin 2)))
    ((⊤ : SimpleGraph (Fin 2)).induce (blockSet (id : Fin 2 → Fin 2) i : Set (Fin 2)))
  rw [← he]
  have hz : Q810.mismatches
      ((⊥ : SimpleGraph (Fin 2)).induce (blockSet (id : Fin 2 → Fin 2) i : Set (Fin 2)))
      ((⊥ : SimpleGraph (Fin 2)).induce (blockSet (id : Fin 2 → Fin 2) i : Set (Fin 2))) = ∅ := by
    ext q
    simp
  rw [Q810.distance,hz] <;> simp

theorem guard_sameQuotient :
    SameQuotient (id : Fin 2 → Fin 2) (⊥ : SimpleGraph (Fin 2))
      (⊥ : SimpleGraph (Fin 2)) := by
  intro x y _
  rfl

theorem guard_false : ¬ WrongGuardGoal (id : Fin 2 → Fin 2) (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  have he := h (⊥ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) guard_sameQuotient
  rw [guard_distance,guard_weighted_zero] at he
  omega

end Q810.ModularChallenge
