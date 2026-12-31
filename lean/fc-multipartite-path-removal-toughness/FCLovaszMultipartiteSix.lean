/- Uncompiled. Literal six-vertex K_{2,2,2} lower witness for FC path-removal,
   even for arbitrary walks. No finite graph search. -/
import FCLovaszMultipartiteRemoval

namespace FCLovaszMultipartite
open Finset SimpleGraph

theorem isKConnected_induce_congr {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S T : Set V)
    [fS : Fintype S] [fT : Fintype T] (he : S = T) :
    IsKConnected (G.induce S) k ↔ IsKConnected (G.induce T) k := by
  subst T
  have hi : fS = fT := Subsingleton.elim _ _
  cases hi
  rfl

def label6 (x : Fin 6) : Fin 3 := ⟨x.val/2,by omega⟩
def graph6 : SimpleGraph (Fin 6) := partGraph label6

theorem graph6_four_connected : IsKConnected graph6 4 := by
  change IsKConnected (partGraph label6) 4
  apply (exact_multipartite_connected _ _).mpr
  refine ⟨by decide,?_⟩
  unfold outside label6
  decide +kernel

theorem graph6_cut_obstruction :
    ∀ z : Fin 6, label6 z≠label6 0 → ∃ i,
      label6 0≠i ∧ label6 1≠i ∧ label6 z≠i ∧
      (outside label6 i).card ≤ 2+2 := by
  unfold outside label6
  decide +kernel

theorem graph6_no_removable_walk (P : graph6.Walk 0 1) :
    ¬ IsKConnected (graph6.induce {v | v ∉ P.support}) 2 := by
  have H := no_removable_walk (c:=label6) (x:=0) (y:=1)
    (by decide) (by decide) 2 graph6_cut_obstruction P
  have he : ((P.support.toFinset : Set (Fin 6))ᶜ) = {v | v ∉ P.support} := by
    ext v
    simp
  change ¬ IsKConnected (graph6.induce ((P.support.toFinset : Set (Fin 6))ᶜ)) 2 at H
  exact fun h => H ((isKConnected_induce_congr graph6 2 _ _ he).mpr h)

-- The original FC path hypothesis (induced or not) implies this obstruction.
theorem graph6_no_removable_path :
    ¬ ∃ P : graph6.Walk 0 1,
      P.IsPath ∧ IsKConnected (graph6.induce {v | v ∉ P.support}) 2 := by
  rintro ⟨P,_,h⟩
  exact graph6_no_removable_walk P h

end FCLovaszMultipartite
