import Q810Dominance

namespace Q810
open SimpleGraph
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

theorem part_card (A : Finset V) : Fintype.card (Part A) = A.card := by
  exact Fintype.card_coe A

theorem shore_card_split (A : Finset V) : A.card + (opposite A).card = Fintype.card V := by
  have h := Finset.card_sdiff_of_subset (Finset.subset_univ A)
  have hA : A.card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ A)
  change (opposite A).card = (Finset.univ : Finset V).card - A.card at h
  rw [Finset.card_univ] at h
  omega

theorem two_le_part_card (A : Finset V) (u v : Part A) (hne : u ≠ v) :
    2 ≤ A.card := by
  have hsub : ({u.val,v.val} : Finset V) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact u.property
    · exact v.property
  have hcard : ({u.val,v.val} : Finset V).card = 2 := by
    simp [child_ne_parent_ne A hne]
  have h := Finset.card_le_card hsub
  omega

theorem B_join_child (G : SimpleGraph V) (A : Finset V) (hG : CrossComplete G A)
    (hB : B (G.induce (A : Set V))) : B G := by
  obtain ⟨u,v,huv,hle⟩ := hB
  refine ⟨u.val,v.val,child_ne_parent_ne A huv,?_⟩
  rw [toggle_join_distance G A hG u v]
  rw [part_card A] at hle
  have hcard := shore_card_split A
  have hexp : A.card - 2 ≤ Fintype.card V - 2 := by omega
  exact hle.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hexp)

theorem B_union_child (G : SimpleGraph V) (A : Finset V) (hG : NoCross G A)
    (hB : B (G.induce (A : Set V))) : B G := by
  obtain ⟨u,v,huv,hle⟩ := hB
  refine ⟨u.val,v.val,child_ne_parent_ne A huv,?_⟩
  rw [toggle_union_distance G A hG u v]
  rw [part_card A] at hle
  have hs := shore_card_split A
  have htwo := two_le_part_card A u v huv
  have hexp : (A.card - 2) + (opposite A).card = Fintype.card V - 2 := by omega
  calc
    _ ≤ 2 ^ (A.card - 2) * 2 ^ (opposite A).card := Nat.mul_le_mul_right _ hle
    _ = _ := by rw [← pow_add,hexp]

theorem distinct_cross_of_subsingleton_shores (A : Finset V)
    (hA : Subsingleton (Part A)) (hB : Subsingleton (Part (opposite A)))
    {x y : V} (hne : x ≠ y) :
    (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact False.elim (hne (congrArg Subtype.val (hA.elim ⟨x,hx⟩ ⟨y,hy⟩)))
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hy,hx⟩
  · exact False.elim (hne (congrArg Subtype.val (hB.elim
      ⟨x,(mem_opposite A x).mpr hx⟩ ⟨y,(mem_opposite A y).mpr hy⟩)))

theorem top_of_complete_subsingleton_shores (G : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (hA : Subsingleton (Part A))
    (hB : Subsingleton (Part (opposite A))) : G = ⊤ := by
  ext x y
  change G.Adj x y ↔ x ≠ y
  refine ⟨fun h => h.ne,?_⟩
  intro h
  rcases distinct_cross_of_subsingleton_shores A hA hB h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact hG x y hx hy
  · exact (hG y x hy hx).symm

theorem bot_of_noCross_subsingleton_shores (G : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hA : Subsingleton (Part A))
    (hB : Subsingleton (Part (opposite A))) : G = ⊥ := by
  ext x y
  change G.Adj x y ↔ False
  refine ⟨?_,False.elim⟩
  intro h
  rcases distinct_cross_of_subsingleton_shores A hA hB h.ne with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact hG x y hx hy h
  · exact hG y x hy hx h.symm

theorem edge_top_of_subsingleton_shores (A : Finset V)
    (hA : Subsingleton (Part A)) (hB : Subsingleton (Part (opposite A)))
    (u v : V) (hu : u ∈ A) (hv : v ∉ A) : SimpleGraph.edge u v = ⊤ := by
  ext x y
  change (SimpleGraph.edge u v).Adj x y ↔ x ≠ y
  refine ⟨fun h => h.ne,?_⟩
  intro h
  apply (SimpleGraph.edge_adj _ _ _ _).mpr
  refine ⟨?_,h⟩
  have eqA (z : V) (hz : z ∈ A) : z = u :=
    congrArg Subtype.val (hA.elim ⟨z,hz⟩ ⟨u,hu⟩)
  have eqB (z : V) (hz : z ∉ A) : z = v :=
    congrArg Subtype.val (hB.elim ⟨z,(mem_opposite A z).mpr hz⟩
      ⟨v,(mem_opposite A v).mpr hv⟩)
  rcases distinct_cross_of_subsingleton_shores A hA hB h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact Or.inl ⟨eqA x hx,eqB y hy⟩
  · exact Or.inr ⟨eqB x hx,eqA y hy⟩

theorem B_join_two_shores (G : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (hA : Subsingleton (Part A))
    (hB : Subsingleton (Part (opposite A))) (u v : V) (hu : u ∈ A) (hv : v ∉ A) :
    B G := by
  classical
  have hne : u ≠ v := fun e => hv (e ▸ hu)
  have he := top_of_complete_subsingleton_shores G A hG hA hB
  subst G
  have ha : (⊤ : SimpleGraph V).Adj u v := hne
  refine ⟨u,v,hne,?_⟩
  rw [edgeToggle,if_pos ha,top_cross_delete_one A u v hu hv]
  have hp : 0 < (2 : Nat) ^ (Fintype.card V - 2) := Nat.pow_pos (by decide)
  omega

theorem B_union_two_shores (G : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hA : Subsingleton (Part A))
    (hB : Subsingleton (Part (opposite A))) (u v : V) (hu : u ∈ A) (hv : v ∉ A) :
    B G := by
  classical
  have hne : u ≠ v := fun e => hv (e ▸ hu)
  have he := bot_of_noCross_subsingleton_shores G A hG hA hB
  subst G
  have ht := edge_top_of_subsingleton_shores A hA hB u v hu hv
  have hdel : (⊤ : SimpleGraph V) \ SimpleGraph.edge u v = ⊥ := by
    rw [ht]
    ext x y
    simp [SimpleGraph.sdiff_adj]
  have hone := top_cross_delete_one A u v hu hv
  rw [hdel] at hone
  have hn : ¬ (⊥ : SimpleGraph V).Adj u v := by simp
  refine ⟨u,v,hne,?_⟩
  rw [edgeToggle,if_neg hn,bot_sup_eq,ht,dominance_distance_symm,hone]
  have hp : 0 < (2 : Nat) ^ (Fintype.card V - 2) := Nat.pow_pos (by decide)
  omega

theorem good_join (G : SimpleGraph V) (A : Finset V)
    (hG : CrossComplete G A) (hA : Good (G.induce (A : Set V)))
    (hB : Good (G.induce (opposite A : Set V)))
    (u v : V) (hu : u ∈ A) (hv : v ∉ A) : Good G := by
  refine ⟨D_join G A hG hA.1 hB.1,Or.inr ?_⟩
  rcases hA.2 with hsA | hbA
  · rcases hB.2 with hsB | hbB
    · exact B_join_two_shores G A hG hsA hsB u v hu hv
    · exact B_join_child G (opposite A) (cross_opposite G A hG) hbB
  · exact B_join_child G A hG hbA

theorem good_union (G : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hA : Good (G.induce (A : Set V)))
    (hB : Good (G.induce (opposite A : Set V)))
    (u v : V) (hu : u ∈ A) (hv : v ∉ A) : Good G := by
  have hcap : B G := by
    rcases hA.2 with hsA | hbA
    · rcases hB.2 with hsB | hbB
      · exact B_union_two_shores G A hG hsA hsB u v hu hv
      · exact B_union_child G (opposite A) (noCross_opposite G A hG) hbB
    · exact B_union_child G A hG hbA
  exact ⟨D_union_of_cap G A hG hA.1 hB.1 hcap,Or.inr hcap⟩

end Q810
