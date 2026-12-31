import FCDominatingToughness
import Mathlib.Tactic.NormNum
import Mathlib.SetTheory.Cardinal.NatCard

open SimpleGraph
open scoped Classical
namespace FCDominatingToughness

private abbrev triangle := (⊤ : SimpleGraph (Fin 3))
private abbrev cut : Set (Fin 3) := {2}
private abbrev after := eraseEdge triangle 0 1

theorem triangle_edge : triangle.Adj 0 1 := by
  change (0 : Fin 3) ≠ 1
  decide

theorem triangle_dominating : Dominating triangle 0 1 := by
  intro w
  change w ≠ 0 ∨ w ≠ 1
  by_cases h : w = 0
  · right
    rw [h]
    decide
  · exact Or.inl h

private theorem zero_mem : (0 : Fin 3) ∉ cut := by decide
private theorem one_mem : (1 : Fin 3) ∉ cut := by decide

/-- The residual graph really is empty on both surviving endpoints. -/
theorem triangle_cut_bot : after.induce cutᶜ = ⊥ := by
  ext x y
  change after.Adj (x : Fin 3) (y : Fin 3) ↔ False
  rw [deleteEdges_adj, Set.mem_singleton_iff]
  change ((x : Fin 3) ≠ y ∧ s((x : Fin 3),(y : Fin 3)) ≠ s((0 : Fin 3),1)) ↔ False
  refine ⟨?_, False.elim⟩
  intro h
  have hx : (x : Fin 3) ≠ 2 := fun h2 => x.property (Set.mem_singleton_iff.mpr h2)
  have hy : (y : Fin 3) ≠ 2 := fun h2 => y.property (Set.mem_singleton_iff.mpr h2)
  have hx' : (x : Fin 3) = 0 ∨ (x : Fin 3) = 1 := by omega
  have hy' : (y : Fin 3) = 0 ∨ (y : Fin 3) = 1 := by omega
  rcases hx' with hx0 | hx1 <;> rcases hy' with hy0 | hy1
  · exact h.1 (hx0.trans hy0.symm)
  · exact h.2 (Sym2.eq_iff.mpr (Or.inl ⟨hx0,hy1⟩))
  · exact h.2 (Sym2.eq_iff.mpr (Or.inr ⟨hx1,hy0⟩))
  · exact h.1 (hx1.trans hy1.symm)

theorem triangle_cut_disconnect :
    ¬ (after.induce cutᶜ).Reachable ⟨0,zero_mem⟩ ⟨1,one_mem⟩ := by
  rw [triangle_cut_bot, reachable_bot]
  intro h
  exact (show (0 : Fin 3) ≠ 1 from by decide) (congrArg Subtype.val h)

example : numComponents after cut = 2 := by
  rw [components_after triangle 0 1 triangle_dominating cut zero_mem one_mem,
    if_neg triangle_cut_disconnect]

theorem triangle_not_tough_one : ¬ IsTough after 1 := by
  intro h
  have hh := ((tough_erase_dominating_iff triangle 0 1 triangle_edge
    triangle_dominating 1).mp h).2 cut zero_mem one_mem triangle_cut_disconnect
  norm_num [cut, Set.ncard_singleton] at hh

example : IsTough triangle 1 := by
  intro S hS
  have hpre : (triangle.induce Sᶜ).Preconnected := by
    rw [induce_top]
    exact preconnected_top
  haveI : Subsingleton (triangle.induce Sᶜ).ConnectedComponent :=
    hpre.subsingleton_connectedComponent
  have hc : numComponents triangle S ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr inferInstance
  omega

#print axioms card_components_of_two_cover
#print axioms erase_induce_eq_of_lost
#print axioms components_eq_of_lost
#print axioms components_before
#print axioms components_after
#print axioms tough_erase_dominating_iff
#print axioms triangle_edge
#print axioms triangle_dominating
#print axioms triangle_cut_bot
#print axioms triangle_cut_disconnect
#print axioms triangle_not_tough_one
end FCDominatingToughness
