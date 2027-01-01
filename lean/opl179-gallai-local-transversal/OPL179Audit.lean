import OPL179Triangle

open OPL179

def fixtureAdj (x y : Fin 6) : Prop :=
  ((x = 0 ∨ x = 3 ∨ x = 4) ∧ y = 1) ∨
  ((y = 0 ∨ y = 3 ∨ y = 4) ∧ x = 1) ∨
  ((x = 0 ∨ x = 4 ∨ x = 5) ∧ y = 2) ∨
  ((y = 0 ∨ y = 4 ∨ y = 5) ∧ x = 2) ∨
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

instance : DecidableRel fixtureAdj := fun x y => by
  unfold fixtureAdj
  infer_instance

def fixtureGraph : SimpleGraph (Fin 6) where
  Adj := fixtureAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fixtureGraph.Adj := inferInstanceAs (DecidableRel fixtureAdj)

def fixtureShore (x : Fin 6) : Bool := decide (x = 1 ∨ x = 2)
def fixturePath : List (Fin 6) := [3,1,4,2,5]

theorem fixture_anti : CoSimplicial fixtureGraph 0 := by
  change ∀ x y : Fin 6, ¬fixtureAdj 0 x → ¬fixtureAdj 0 y → ¬fixtureAdj x y
  decide

theorem fixture_path : PathList fixtureGraph fixturePath := by
  refine ⟨by decide,by decide,?_⟩
  simp [fixturePath,List.isChain_cons_cons,fixtureGraph,fixtureAdj,List.isChain_singleton]

theorem fixture_longest : Longest fixtureGraph fixturePath := by
  refine ⟨fixture_path,?_⟩
  intro q hq
  have hcov : ∀ x y : Fin 6, fixtureAdj x y → fixtureShore x ∨ fixtureShore y := by decide
  have hc : q.IsChain (fun x y => fixtureShore x ∨ fixtureShore y) := by
    apply hq.2.2.imp
    intro x y h
    exact hcov x y h
  have hn : (q.filter fixtureShore).toFinset ⊆ ({1,2} : Finset (Fin 6)) := by
    intro x hx
    have h := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    simpa [fixtureShore] using h
  have hcard := Finset.card_le_card hn
  rw [filter_card fixtureShore hq.2.1] at hcard
  have htwo : ({1,2} : Finset (Fin 6)).card = 2 := by decide
  rw [htwo] at hcard
  have hslack : headSlack fixtureShore q ≤ 1 := by
    cases q with
    | nil => simp [headSlack]
    | cons a r => cases h : fixtureShore a <;> simp [headSlack,h]
  have hu := shore_upper fixtureShore q hc
  change q.length ≤ 5
  omega

theorem fixture_omit : (0 : Fin 6) ∉ fixturePath := by decide

theorem fixture_neighbors_gallai : GallaiVertex fixtureGraph 1 ∧ GallaiVertex fixtureGraph 2 := by
  rcases coSimplicial_dichotomy fixtureGraph 0 ⟨1,by decide⟩ fixture_anti with h|h
  · exact (fixture_omit (h fixturePath fixture_longest)).elim
  · exact ⟨h 1 (by decide),h 2 (by decide)⟩

#print axioms edge_path
#print axioms longest_two
#print axioms prepend_path
#print axioms omit_head
#print axioms omit_last
#print axioms omit_pair
#print axioms omitted_neighbor_in_path
#print axioms shore_upper
#print axioms shore_lower
#print axioms filter_card
#print axioms coSimplicial_dichotomy
#print axioms coSimplicial_gallai
#print axioms triangle_corner_coSimplicial
#print axioms triangle_two_attachment_gallai
#print axioms fixture_longest
#print axioms fixture_neighbors_gallai
