import LovaszFourSevenAudit
namespace LovaszMin
-- Independent import uses native Mathlib matching statement.
open Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V ≤ 8) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
      M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤4 :=
  FourSevenQualification.original_t4_excludes_through_eight G Z hn hZ ha hm

-- Positives and independent rejection controls for the finite local path test.
example : FourSevenPaths.validFamily false FourSevenPaths.stopFamily = true :=
  FourSevenPaths.control_no_extra_valid_111
example : FourSevenPaths.validFamily true FourSevenPaths.stopFamily = true :=
  FourSevenPaths.control_no_extra_valid_210
example : FourSevenPaths.rightStarts false FourSevenPaths.wrongSeedFamily
    (FourSevenPaths.extraEdges false FourSevenPaths.wrongSeedFamily)=false :=
  FourSevenPaths.control_wrong_seed
example : FourSevenPaths.forcedExtra false FourSevenPaths.bypassFamily
    (FourSevenPaths.extraEdges false FourSevenPaths.bypassFamily)=false :=
  FourSevenPaths.control_unforced_edge
example : FourSevenPaths.noCycles (FourSevenPaths.extraEdges true FourSevenPaths.cycleFamily)=false :=
  FourSevenPaths.control_cycle

#check FourSevenQualification.original_t4_excludes_through_eight
#check FourQualification.original_t4_exists_thirteen
#print axioms FourSevenQualification.original_t4_excludes_through_eight
#print axioms FourSevenQualification.original_t4_excludes_through_seven
#print axioms FourQualification.original_t4_exists_thirteen
#print axioms FourSevenPaths.control_wrong_seed
#print axioms FourSevenPaths.control_unforced_edge
#print axioms FourSevenPaths.control_cycle
end LovaszMin
