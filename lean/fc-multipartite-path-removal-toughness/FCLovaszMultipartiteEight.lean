/- Uncompiled. Genuine k=3 complete multipartite obstruction K_{2,3,3}.
   Every walk from the two first-part vertices fails the residual requirement. -/
import FCLovaszMultipartiteSix

namespace FCLovaszMultipartite
open Finset SimpleGraph

def label8 (x : Fin 8) : Fin 3 := if x.val<2 then 0 else if x.val<5 then 1 else 2
def graph8 : SimpleGraph (Fin 8) := partGraph label8

theorem graph8_five_connected : IsKConnected graph8 5 := by
  change IsKConnected (partGraph label8) 5
  apply (exact_multipartite_connected _ _).mpr
  refine ⟨by decide,?_⟩
  unfold outside label8
  decide +kernel

theorem graph8_cut_obstruction :
    ∀ z : Fin 8, label8 z≠label8 0 → ∃ i,
      label8 0≠i ∧ label8 1≠i ∧ label8 z≠i ∧
      (outside label8 i).card ≤ 3+2 := by
  unfold outside label8
  decide +kernel

theorem graph8_no_removable_walk (P : graph8.Walk 0 1) :
    ¬ IsKConnected (graph8.induce {v | v ∉ P.support}) 3 := by
  have H := no_removable_walk (c:=label8) (x:=0) (y:=1)
    (by decide) (by decide) 3 graph8_cut_obstruction P
  have he : ((P.support.toFinset : Set (Fin 8))ᶜ) = {v | v ∉ P.support} := by
    ext v
    simp
  change ¬ IsKConnected (graph8.induce ((P.support.toFinset : Set (Fin 8))ᶜ)) 3 at H
  exact fun h => H ((isKConnected_induce_congr graph8 3 _ _ he).mpr h)

theorem graph8_no_removable_path :
    ¬ ∃ P : graph8.Walk 0 1,
      P.IsPath ∧ IsKConnected (graph8.induce {v | v ∉ P.support}) 3 := by
  rintro ⟨P,_,h⟩
  exact graph8_no_removable_walk P h

end FCLovaszMultipartite
