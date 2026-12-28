/- Compile only after all 382 certificate blocks, all 102 row proofs,
   all three profiles, and the final original graph theorem are GREEN. -/
import LovaszFourNineUnionFinal
import LovaszFourNineNative
import LovaszFourSmallAudit

namespace LovaszMin.FourNineUnionNativeAudit
open Classical FourNineReduction FourNineUnionCertificate FourNineUnionSemantics FourNineUnionFast
noncomputable section

theorem original_t4_excludes_through_ten_by_union
    {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V≤10) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤4 :=
  FourNineQualification.original_t4_excludes_through_ten_of_nine
    original_bad9_excluded G Z hn hZ ha hm

/-- The alternate certificate cannot identify the same selected map
    as a different matching. -/
theorem reject_identical_alternative :
    fastCheck 2 (selected 33 0 0 0) (.alt 0 33)=false := by rfl

/-- A self-loop cannot be supplied as a real outside forced edge. -/
theorem reject_loop_fourth_witness :
    fastCheck 4 (selected 33 0 0 0) (.fourth 0 0 0)=false := by rfl

#check original_t4_excludes_through_ten_by_union
#check FourQualification.original_t4_exists_thirteen
#print axioms original_t4_excludes_through_ten_by_union
#print axioms FourQualification.original_t4_exists_thirteen
#print axioms reject_identical_alternative
#print axioms reject_loop_fourth_witness
end
end LovaszMin.FourNineUnionNativeAudit
