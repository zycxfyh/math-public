import ConnectedSixOriginal

namespace ConnectedSix
universe u
variable {V : Type u} (S : SimpleGraph V) (c : V→Bool)

def orientEdge (x : OrientedEdge S c) : S.edgeSet :=
  ⟨Sym2.mk x.val.1.val x.val.2.val, x.property⟩

theorem orient_inj : Function.Injective (orientEdge S c) := by
  intro x y h
  have hh := congrArg Subtype.val h
  change Sym2.mk x.val.1.val x.val.2.val = Sym2.mk y.val.1.val y.val.2.val at hh
  rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · have hc1 := x.val.1.property
    have hc2 := y.val.2.property
    rw [h1,hc2] at hc1
    contradiction

theorem orient_surj (hc : ∀ a b, S.Adj a b → c a ≠ c b) :
    Function.Surjective (orientEdge S c) := by
  intro x
  obtain ⟨z,hz⟩ := x
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective z
  have ha : S.Adj a b := hz
  cases ca : c a
  · refine ⟨⟨(⟨a,ca⟩,⟨b,right_colour S c hc ca ha⟩),ha⟩,rfl⟩
  · have cb : c b=false := left_colour S c hc ca ha.symm
    refine ⟨⟨(⟨b,cb⟩,⟨a,ca⟩),ha.symm⟩,?_⟩
    exact Subtype.ext Sym2.eq_swap

noncomputable def orientedEdgeEquiv
    (hc : ∀ a b, S.Adj a b → c a ≠ c b) : OrientedEdge S c ≃ S.edgeSet :=
  Equiv.ofBijective _ ⟨orient_inj S c,orient_surj S c hc⟩

def splitVertex : (LeftSide c ⊕ RightSide c) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if h : c v=false then .inl ⟨v,h⟩ else .inr ⟨v,by cases hcv : c v <;> simp_all⟩
  left_inv := by
    intro x
    rcases x with x|x <;> simp [x.property]
  right_inv := by intro x; dsimp; split_ifs <;> rfl

/-- Reversing the two terminals also exchanges the distinguished endpoints in 
both K3,3 blocks, and is a genuine symmetry of the local replacement. -/
def flipVertex (i : Fin 16) : Fin 16 :=
  ![1,0,5,6,7,2,3,4,11,12,13,8,9,10,15,14] i

theorem flip_vertex_involution : Function.Involutive flipVertex := by unfold Function.Involutive; decide

theorem flip_edge_cover : ∀ i : Fin 22, ∃ j : Fin 22,
    (flipVertex (ends i).1,flipVertex (ends i).2) = ends j ∨
    (flipVertex (ends i).1,flipVertex (ends i).2) = (ends j).swap := by decide

theorem partition_divisibility [Fintype S.edgeSet] (h : HasConnectedSixPartition S) :
    6 ∣ Fintype.card S.edgeSet := by
  classical
  obtain ⟨P,f,_⟩ := h
  letI : Finite (P × Fin 6) := Finite.of_injective f f.injective
  letI : Finite P := Finite.of_injective (fun p => (p,(0:Fin 6))) (fun _ _ hh => congrArg Prod.fst hh)
  letI : Fintype P := Fintype.ofFinite P
  have hcard := Fintype.card_congr f
  rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] at hcard
  exact ⟨Fintype.card P,hcard.symm⟩

/-- Concrete K3,3 original native positive control. -/
def c33 (v : Fin 6) : Bool := decide (v.val < 3)
def k33 : SimpleGraph (Fin 6) where
  Adj a b := c33 a ≠ c33 b
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

instance : DecidableRel k33.Adj := by unfold k33; infer_instance

theorem k33_cubic : ∀ v, k33.degree v=3 := by decide
theorem k33_partition : HasConnectedSixPartition (inflateBipartite k33 c33) :=
  original_bipartite_cubic_converse k33 c33 (fun _ _ h => h) k33_cubic

-- A graph with one edge cannot have a six-edge partition.
theorem reject_one_edge : ¬ HasConnectedSixPartition (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  have key := partition_divisibility _ h
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 2)).edgeSet=1 := by decide
  rw [hcard] at key
  exact (by decide : ¬ 6∣1) key

-- K3 has no proper two-colouring; a smaller non-cubic graph cannot use the degree-three theorem.
example : ¬ ∃ c : Fin 3→Bool, ∀ a b : Fin 3, a≠b → c a≠c b := by decide
example : ¬ (∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v=3) := by decide

-- #print axioms orient_inj
-- #print axioms orient_surj
-- #print axioms orientedEdgeEquiv
-- #print axioms splitVertex
-- #print axioms flip_edge_cover
-- #print axioms partition_divisibility
-- #print axioms original_bipartite_cubic_converse
-- #print axioms k33_partition
-- #print axioms reject_one_edge
end ConnectedSix
