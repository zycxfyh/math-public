import LovaszCheck0
import LovaszCheck1
import LovaszCheck2
import LovaszCheck3
import LovaszCheck4
import LovaszCheck5Rows
import LovaszSix

namespace LovaszMin
theorem all_smaller_excluded {n} (hn : n < 7) (g : Graph n)
    (ds : Fin 3 → Option (Fin n)) (ha : Admissible g ds) (hm : Minimal g ds) :
    ¬ Violates g := by
  have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases he with h | h | h | h | h | h | h <;> subst n
  · exact check_excludes check_0 g ds ha hm
  · exact check_excludes check_1 g ds ha hm
  · exact check_excludes check_2 g ds ha hm
  · exact check_excludes check_3 g ds ha hm
  · exact check_excludes check_4 g ds ha hm
  · exact check_excludes check_5 g ds ha hm
  · exact six_excluded g ds ha hm

theorem lovasz_minimum_seven :
    (∃ g : Graph 7, ∃ ds : Fin 3 → Option (Fin 7),
      Admissible g ds ∧ Minimal g ds ∧ ¬ Bipartite g ∧ Violates g)
    ∧ (∀ n < 7, ∀ (g : Graph n) (ds : Fin 3 → Option (Fin n)),
      Admissible g ds → Minimal g ds → ¬ Violates g) :=
  ⟨⟨g7,marks,seven_vertex_counterexample⟩, fun _ hn g ds ha hm =>
    all_smaller_excluded hn g ds ha hm⟩

#print axioms pairings_complete
#print axioms allMatchingMaps_complete
#print axioms check_excludes
#print axioms all_smaller_excluded
#print axioms lovasz_minimum_seven
end LovaszMin
