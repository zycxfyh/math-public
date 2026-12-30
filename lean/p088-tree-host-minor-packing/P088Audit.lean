import P088MinorOriginal

namespace P088.Audit
open SimpleGraph

private theorem path_two_tree : (pathGraph 2).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_pathGraph_add_one 1,?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  decide

private theorem path_three_tree : (pathGraph 3).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected_pathGraph_add_one 2,?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  decide

def single (i : Fin 2) : Set (Fin 2) := {i}

private theorem single_connected (i : Fin 2) : WalkConnected (pathGraph 2) (single i) := by
  refine ⟨⟨i,by simp [single]⟩,?_⟩
  intro x hx y hy
  have h1 : x = i := by simpa [single] using hx
  have h2 : y = i := by simpa [single] using hy
  subst x
  subst y
  exact ⟨.nil,by simp [single]⟩

theorem path_two_dist_le_one (x y : Fin 2) : (pathGraph 2).dist x y ≤ 1 := by
  by_cases h : x = y
  · subst y
    simp
  · have ha : (pathGraph 2).Adj x y := by simpa [pathGraph_two_eq_top] using h
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha]

/-- Odd distance d=1: there cannot be two models >1 apart, even though
    one radius-zero center cannot hit both singleton models. -/
theorem no_far_two_singleton (P : Finset (Fin 2))
    (hp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Far (pathGraph 2) 1 (single i) (single j)) :
    P.card < 2 := by
  have h : P.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    by_contra hn
    have hh := hp i hi j hj hn i (by simp [single]) j (by simp [single])
    exact (not_lt_of_ge (path_two_dist_le_one i j)) hh)
  omega

theorem odd_radius_zero_false :
    ¬ ∃ X : Finset (Fin 2), X.card < 2 ∧
      ∀ i, ∃ x ∈ X, ∃ y ∈ single i, (pathGraph 2).dist x y ≤ 0 := by
  rintro ⟨X,hX,h⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := h 0
  obtain ⟨z,hz,w,hw,hzw⟩ := h 1
  have hy' : y = 0 := by simpa [single] using hy
  have hw' : w = 1 := by simpa [single] using hw
  have hx0 : x = 0 :=
    ((path_two_tree.connected.dist_eq_zero_iff).mp (Nat.le_zero.mp hxy)).trans hy'
  have hz1 : z = 1 :=
    ((path_two_tree.connected.dist_eq_zero_iff).mp (Nat.le_zero.mp hzw)).trans hw'
  have hcard : X.card ≤ 1 := by omega
  have he := Finset.card_le_one.mp hcard x hx z hz
  exact (by decide : (0 : Fin 2) ≠ 1) (hx0.symm.trans (he.trans hz1))

theorem odd_radius_one_true :
    ∃ X : Finset (Fin 2), X.card < 2 ∧
      ∀ i, ∃ x ∈ X, ∃ y ∈ single i, (pathGraph 2).dist x y ≤ 1 := by
  obtain ⟨X,hX,hh⟩ := tree_far_apart path_two_tree 0 single single_connected
    Finset.univ 1 2 (fun P _ h => no_far_two_singleton P h)
  exact ⟨X,hX,fun i => hh i (Finset.mem_univ i)⟩

/-- Countercontrol for the essential connected-region hypothesis.
    Three pairwise intersecting pairs on a 3-vertex path have empty total
    intersection; the region {0,2} is disconnected. -/
def disconnected_family (i : Fin 3) : Finset (Fin 3) :=
  if i = 0 then {0,1} else if i = 1 then {1,2} else {0,2}

theorem disconnected_pair_intersects :
    ∀ i j : Fin 3, ∃ x : Fin 3, x ∈ disconnected_family i ∧ x ∈ disconnected_family j := by decide

theorem disconnected_no_one_hit :
    ¬ ∃ X : Finset (Fin 3), X.card < 2 ∧
      ∀ i : Fin 3, ∃ x ∈ X, x ∈ disconnected_family i := by decide

theorem disconnected_no_far_two (P : Finset (Fin 3))
    (hp : ∀ i ∈ P, ∀ j ∈ P, i ≠ j →
      Far (pathGraph 3) 0 (↑(disconnected_family i) : Set (Fin 3))
        (↑(disconnected_family j) : Set (Fin 3))) : P.card < 2 := by
  have h : P.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    by_contra hn
    obtain ⟨x,hxi,hxj⟩ := disconnected_pair_intersects i j
    have hf := hp i hi j hj hn x hxi x hxj
    simpa using hf)
  omega

theorem disconnected_guard :
    ¬ WalkConnected (pathGraph 3) (↑(disconnected_family 2) : Set (Fin 3)) := by
  intro h
  obtain ⟨p,hp⟩ := h.2 0 (by decide) 2 (by decide)
  have hm : (1 : Fin 3) ∈ p.support :=
    SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin 3) p (by decide) (by decide)
  exact (by decide : (1 : Fin 3) ∉ disconnected_family 2) (hp 1 hm)

#print axioms P088.tree_host_minor_alternative
#print axioms P088.tree_far_apart_native
#print axioms odd_radius_zero_false
#print axioms odd_radius_one_true
#print axioms disconnected_guard

end P088.Audit
