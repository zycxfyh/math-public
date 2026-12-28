import LovaszBipartiteBasisEquality

namespace LovaszMin.BipartiteBasis.Audit
open Classical Relation
noncomputable section

theorem singleton_admissible : Admissible (mark (⊥ : SimpleGraph Unit) (fun _ : Unit=>())) := by
  intro i
  refine ⟨fun _ _=>False,fun _ _ h=>h,fun _ _ h=>False.elim h,?_⟩
  intro x hx
  cases x
  change () ∉ ({()} : Finset Unit) at hx
  simp at hx

theorem singleton_basis : Basis (mark (⊥ : SimpleGraph Unit) (fun _ : Unit=>())) := by
  apply basis_of_reduced _ _ singleton_admissible
  · intro a b h
    exact False.elim h
  · intro u v hu hv hlu hlv
    exact hu () (Subsingleton.elim _ _)
  · intro u v a b hu hv h1 h2
    exact hu () (Subsingleton.elim _ _)

-- An actual isolated matched pair is admissible but is NOT a basis.
def increased : MarkedGraph Unit := mark (addPair (⊥ : SimpleGraph Unit)) (fun _ : Unit=>Sum.inl ())

theorem increased_admissible : Admissible increased := by
  intro i
  exact (addPair_perfect _ _).mpr (singleton_admissible i)

theorem increased_not_basis : ¬Basis increased := by
  intro h
  let A := mark (⊥ : SimpleGraph Unit) (fun _ : Unit=>())
  let e : addPair A.G ≃g increased.G := ⟨Equiv.refl _,by intro x y; rfl⟩
  exact ((basis_iff_last _).mp h).2 ⟨A,singleton_admissible,Step.pair e (fun _=>rfl)⟩

-- Genuine subdivision of the old matched edge preserves admissibility
-- but cannot produce a basis; a real original predecessor is exhibited.
def increasedSub : MarkedGraph Unit :=
  mark (subdivide increased.G (.inr false) (.inr true)) (fun _ : Unit=>Sum.inl (Sum.inl ()))

theorem increased_sub_admissible : Admissible increasedSub := by
  intro i
  exact sub_perfect_forward (G:=increased.G) (a:=.inr false) (b:=.inr true)
    (by change false≠true; decide) (increased_admissible i)

theorem increased_sub_not_basis : ¬Basis increasedSub := by
  intro h
  let e : subdivide increased.G (.inr false) (.inr true) ≃g increasedSub.G :=
    ⟨Equiv.refl _,by intro x y; rfl⟩
  exact ((basis_iff_last _).mp h).2 ⟨increased,increased_admissible,
    Step.subdivision (.inr false) (.inr true) (by change false≠true; decide) e (fun _=>rfl)⟩

theorem positive_1 : 1∈BasisOrders 1 := (basis_order_sharp 1 (by decide)).1
theorem positive_2 : 3∈BasisOrders 2 := (basis_order_sharp 2 (by decide)).1
theorem positive_3 : 7∈BasisOrders 3 := (basis_order_sharp 3 (by decide)).1
theorem positive_4 : 11∈BasisOrders 4 := (basis_order_sharp 4 (by decide)).1
theorem positive_5 : 15∈BasisOrders 5 := (basis_order_sharp 5 (by decide)).1
theorem positive_10 : 35∈BasisOrders 10 := (basis_order_sharp 10 (by decide)).1
theorem negative_1 : 3∉BasisOrders 1 := by
  intro h; have hh := (basis_order_sharp 1 (by decide)).2 h; norm_num at hh
theorem negative_2 : 5∉BasisOrders 2 := by
  intro h; have hh := (basis_order_sharp 2 (by decide)).2 h; norm_num at hh
theorem negative_3 : 9∉BasisOrders 3 := by
  intro h; have hh := (basis_order_sharp 3 (by decide)).2 h; norm_num at hh
theorem negative_4 : 13∉BasisOrders 4 := by
  intro h; have hh := (basis_order_sharp 4 (by decide)).2 h; norm_num at hh

#check bipartite_basis_iff_greg
#check basis_order_sharp
#check maximum_iff_cubic_greg
#check basis_restricted_bipartite

#print axioms addPair_perfect
#print axioms sub_perfect
#print axioms Step.preserves
#print axioms chain_grows
#print axioms basis_iff_last
#print axioms basis_edgeMinimal
#print axioms basis_no_pair
#print axioms basis_no_clean
#print axioms basis_of_reduced
#print axioms basis_all_active
#print axioms unmarked_one_child_clean
#print axioms basis_unmarked_high
#print axioms LovaszBipartiteBasisCount.maximal_outdegrees
#print axioms original_basis_iff_tree
#print axioms basis_order_bound
#print axioms basis_maximal_degrees
#print axioms maximal_shape_of_sharp
#print axioms maximal_basis_exists
#print axioms childEdgeEquiv
#print axioms fullTree_isTree
#print axioms onceSub_degree
#print axioms onceSub_iso
#print axioms tree_adj_oriented
#print axioms greg_tree_basis
#print axioms bipartite_basis_iff_greg
#print axioms basis_order_sharp
#print axioms maximal_basis_greg_degrees
#print axioms cubic_tree_card
#print axioms maximum_iff_cubic_greg
#print axioms basis_restricted_bipartite
#print axioms singleton_basis
#print axioms increased_admissible
#print axioms increased_not_basis
#print axioms increased_sub_admissible
#print axioms increased_sub_not_basis
#print axioms positive_1
#print axioms positive_2
#print axioms positive_3
#print axioms positive_4
#print axioms positive_5
#print axioms positive_10
#print axioms negative_1
#print axioms negative_2
#print axioms negative_3
#print axioms negative_4

end
end LovaszMin.BipartiteBasis.Audit
