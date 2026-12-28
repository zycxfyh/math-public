import LovaszBipartiteUpper

open LovaszMin Classical Relation
open LovaszMin.BipartitePairing LovaszMin.BipartiteStructure
open LovaszMin.BipartiteNativeTree LovaszMin.BipartiteUpper

#check LovaszMin.BipartiteReach.reach_of_complement_injection
#check LovaszMin.BipartitePairing.root_reachable
#check LovaszMin.BipartiteFlip.tree_reach_matching
#check LovaszMin.BipartiteStructure.original_tree
#print LovaszMin.BipartiteStructure.OriginalTree
#check LovaszMin.BipartiteNativeTree.activeTree_isTree
#check LovaszMin.BipartiteUpper.singleton_bipartite_high_bound

#print axioms LovaszMin.BipartiteReach.reach_of_complement_injection
#print axioms LovaszMin.BipartitePairing.roots_same_color
#print axioms LovaszMin.BipartitePairing.root_reachable
#print axioms LovaszMin.BipartiteFlip.tree_reach_matching
#print axioms LovaszMin.BipartiteStructure.original_tree_eq
#print axioms LovaszMin.BipartiteStructure.original_leaf_marked
#print axioms LovaszMin.BipartiteStructure.original_tree
#print axioms LovaszMin.BipartiteNativeTree.activeTree_isTree
#print axioms LovaszMin.BipartiteDegrees.original_left_degree
#print axioms LovaszMin.BipartiteDegrees.original_right_degree_le_two
#print axioms LovaszMin.BipartiteUpper.singleton_bipartite_high_bound

-- Positive actual native directed path with two edges; negative control
-- rejects a nontrivial omitted-root exchange if there are no arcs.
example : ReflTransGen (fun u v : Fin 3 => u.val+1=v.val) 0 2 := by
  have h : ReflTransGen (fun u v : Fin 3 => u.val+1=v.val) 0 1 :=
    ReflTransGen.tail (b := 0) .refl (by decide)
  exact h.tail (by decide)
theorem no_arcs_different_roots_impossible {A : Type*} [Finite A] (r s : A)
    (h : r ≠ s) :
    ¬ ∃ f : {u : A // u ≠ s} → {v : A // v ≠ r},
      Function.Injective f ∧ ∀ u, (f u).val = u.val := by
  rintro ⟨f,hf,he⟩
  have ht := LovaszMin.BipartiteReach.reach_of_complement_injection
    (fun (_ _ : A) => False) r s f hf (fun u => Or.inl (he u))
  exact h ((Relation.reflTransGen_iff_eq (fun _ => id)).mp ht).symm

theorem no_tree_incoming_root {A : Type*} (D : A → A → Prop) (r u : A) :
    ¬ LovaszMin.BipartiteReach.TreeArc D r u r :=
  LovaszMin.BipartiteReach.tree_no_root_in

theorem no_two_high_nine {V I : Type*} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I → V) (i0 : I)
    (hn : Fintype.card V = 9)
    (hb : NativeBipartite G)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i, ¬∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑({roots i} : Finset V) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card < 2 := by
  classical
  have h := singleton_bipartite_high_bound G roots i0 hb ha hm
  rw [hn] at h
  have hh := h.trans (min_le_right _ _)
  omega

#print axioms no_arcs_different_roots_impossible
#print axioms no_tree_incoming_root
#print axioms no_two_high_nine
