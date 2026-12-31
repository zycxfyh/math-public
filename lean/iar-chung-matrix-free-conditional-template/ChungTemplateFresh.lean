/- Independent public-safe consumer, no fixed seed or external data. -/
import ChungTemplate
open IARChung50
open IARChung50.Template

namespace IndependentChungTemplateAudit
theorem literal_fin50_no_extension (r : Fin 50 → Fin 50 → Col)
    (arms : Arms (liftReference r)) (pair : SatellitePair (liftReference r))
    (bridge : BridgeCondition (liftReference r)) :
    ¬ ∃ C : V → V → Col, Symm C ∧ NoMono C ∧ OneEdit (liftReference r) C := by
  rintro ⟨C,hs,hg,ho⟩
  exact no_one_edit_of_reference r C arms pair bridge hs hg ho

#print axioms IARChung50.two_cap
#print axioms IARChung50.regular_five
#print axioms IARChung50.clone_block
#print axioms uniform_omits
#print axioms forced_fourth
#print axioms only_bad_edge
#print axioms no_one_edge_extension
#print axioms no_one_edit_of_reference
#print axioms constant_reference_no_bridge
#print axioms literal_fin50_no_extension
end IndependentChungTemplateAudit
