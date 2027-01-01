import OPL179Deletion
import OPL179Audit

open OPL179

def fixtureNativePath :
    fixtureGraph.Walk (fixturePath.head fixture_path.1) (fixturePath.getLast fixture_path.1) :=
  SimpleGraph.Walk.ofSupport (G := fixtureGraph) fixturePath fixture_path.1 fixture_path.2.2

theorem fixture_native_longest : LongestWalk fixtureGraph fixtureNativePath := by
  apply (longestWalk_iff fixtureGraph fixtureNativePath).mpr
  simpa [fixtureNativePath] using fixture_longest

theorem fixture_native_edgeLength : fixtureNativePath.length = 4 := by
  have hs : fixtureNativePath.support = fixturePath := by
    unfold fixtureNativePath
    exact SimpleGraph.Walk.support_ofSupport _ _
  have hlen := fixtureNativePath.length_support
  rw [hs] at hlen
  change 5 = fixtureNativePath.length + 1 at hlen
  omega

theorem fixture_native_neighbors :
    WalkGallaiVertex fixtureGraph 1 ∧ WalkGallaiVertex fixtureGraph 2 :=
  ⟨(walkGallai_iff fixtureGraph 1).mpr fixture_neighbors_gallai.1,
   (walkGallai_iff fixtureGraph 2).mpr fixture_neighbors_gallai.2⟩

def pathFourAdj (x y : Fin 4) : Prop := x.val + 1 = y.val ∨ y.val + 1 = x.val
instance : DecidableRel pathFourAdj := fun x y => by
  unfold pathFourAdj
  infer_instance

def pathFourGraph : SimpleGraph (Fin 4) where
  Adj := pathFourAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel pathFourGraph.Adj := inferInstanceAs (DecidableRel pathFourAdj)

theorem pathFour_cover :
    ∀ x y : Fin 4, ¬pathFourAdj 0 x → ¬pathFourAdj 0 y →
      pathFourAdj x y → x ∈ ({2} : Finset (Fin 4)) ∨ y ∈ ({2} : Finset (Fin 4)) := by
  decide

theorem pathFour_two_transversal : ∃ T : Finset (Fin 4),
    T.card ≤ 2 ∧ WalkTransversal pathFourGraph T := by
  obtain ⟨T,hT,hcover⟩ := deletion_transversal pathFourGraph 0 ({2} : Finset (Fin 4))
    (by decide) ⟨1,by decide,by decide⟩ pathFour_cover
  exact ⟨T,by simpa using hT,hcover⟩

theorem pathFour_not_cosimplicial :
    ¬CoSimplicial pathFourGraph (0 : Fin 4) := by
  intro h
  exact h 2 3 (by decide) (by decide) (by decide)

#print axioms support_pathList
#print axioms ofSupport_isPath
#print axioms longestWalk_iff
#print axioms walkGallai_iff
#print axioms native_coSimplicial_dichotomy
#print axioms native_triangle_gallai
#print axioms longest_induce
#print axioms deletion_transversal
#print axioms antiNeighborhood_cover_transversal
#print axioms fixture_native_longest
#print axioms fixture_native_edgeLength
#print axioms fixture_native_neighbors
#print axioms pathFour_cover
#print axioms pathFour_two_transversal
#print axioms pathFour_not_cosimplicial
