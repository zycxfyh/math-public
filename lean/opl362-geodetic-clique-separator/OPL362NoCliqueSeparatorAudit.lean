-- UNCOMPILED audit: actual three-vertex star is a path.
import OPL362NoCliqueSeparator

namespace GeodeticClique
open SimpleGraph

def pathThree : SimpleGraph (Fin 3) where
  Adj x y := (x = 1 ∧ y ≠ 1) ∨ (y = 1 ∧ x ≠ 1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro x; simp⟩

abbrev PathOutside := ↥(({(1 : Fin 3)} : Set (Fin 3))ᶜ)

def leftEnd : PathOutside := ⟨0, by simp⟩
def rightEnd : PathOutside := ⟨2, by simp⟩

theorem pathThree_delete_middle :
    pathThree.induce ({(1 : Fin 3)} : Set (Fin 3))ᶜ = ⊥ := by
  ext u v
  have hu : u.val ≠ 1 := u.property
  have hv : v.val ≠ 1 := v.property
  change ((u.val = 1 ∧ v.val ≠ 1) ∨ (v.val = 1 ∧ u.val ≠ 1)) ↔ False
  simp [hu,hv]

theorem pathThree_delete_middle_not_preconnected :
    ¬ (pathThree.induce ({(1 : Fin 3)} : Set (Fin 3))ᶜ).Preconnected := by
  intro h
  have hr := h leftEnd rightEnd
  rw [pathThree_delete_middle, reachable_bot] at hr
  exact (by decide : leftEnd ≠ rightEnd) hr

-- Nontriviality of the finite cut witness, and original adjacency.
example : pathThree.Adj (0 : Fin 3) 1 := by
  change ((0 : Fin 3) = 1 ∧ (1 : Fin 3) ≠ 1) ∨ ((1 : Fin 3) = 1 ∧ (0 : Fin 3) ≠ 1)
  decide
example : pathThree.Adj (1 : Fin 3) 2 := by
  change ((1 : Fin 3) = 1 ∧ (2 : Fin 3) ≠ 1) ∨ ((2 : Fin 3) = 1 ∧ (1 : Fin 3) ≠ 1)
  decide

#print axioms no_clique_separator_of_delete_vertex_preconnected
#print axioms pathThree_delete_middle_not_preconnected

end GeodeticClique
