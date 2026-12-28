import LovaszFourSmall

/- Independent original-statement consumer. No additional graph
encoding, certificate or mathematical assumption. A successful native
kernel import and the axiom checks below are qualification gates,
not claims that this as-yet-uncompiled candidate is already proved. -/
namespace LovaszMin.FourQualification
open Classical
noncomputable section

/-- Original graph/matching statement of the t=4 counterexample
existence at order 13. The graph is explicitly nonbipartite; this is
an upper bound, NOT a claim that 13 is the minimum. -/
theorem original_t4_exists_thirteen :
    ∃ (G : SimpleGraph (Fin 13)) (Z : Fin 4 → Finset (Fin 13)),
      (∀ i, (Z i).card ≤ 1) ∧
      (∀ i, ∃ M : G.Subgraph,
        M.verts = (↑(Z i) : Set (Fin 13))ᶜ ∧ M.IsMatching) ∧
      (∀ a b, G.Adj a b → ∃ i,
        ¬ ∃ M : (nativeRemove G a b).Subgraph,
          M.verts = (↑(Z i) : Set (Fin 13))ᶜ ∧ M.IsMatching) ∧
      ¬ NativeBipartite G ∧
      4 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card :=
  matching_thirteen_count

/-- Original numerical bound at every order <= 6, with arbitrary
finite vertex labels and four deletion sets of size at most one.
There is no assumption of distinct roots, nonempty deletion sets,
connectedness or bipartiteness. -/
theorem original_t4_excludes_through_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V ≤ 6) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph,
      M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 4 :=
  FourSmall.matching_at_most_six_count G Z hn hZ ha hm

-- Actual premise and conclusion consumers. The controls carry
-- repeated roots, empty deletion and a rejected 1-factor.
#check g13_admissible
#check g13_minimal
#check g13_nonbipartite
#check FourSmall.factor5_intersect
#check FourSmall.control_first_bad
#check FourSmall.control_other_factors_good
#check FourSmall.control_repeated_admissible
#check FourSmall.control_repeated_not_minimal
#check FourSmall.control_empty_test_impossible

#print axioms original_t4_exists_thirteen
#print axioms original_t4_excludes_through_six
#print axioms FourSmall.control_first_bad
#print axioms FourSmall.control_other_factors_good
#print axioms FourSmall.control_repeated_admissible
#print axioms FourSmall.control_repeated_not_minimal
#print axioms FourSmall.control_empty_test_impossible

end
end LovaszMin.FourQualification
