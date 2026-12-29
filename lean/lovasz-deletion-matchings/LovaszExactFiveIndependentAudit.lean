import LovaszExactFiveOriginalFinal
namespace LovaszMin.ExactFiveGrowth.Audit
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry
  ThirteenDistinctCandidate ExactFiveGrowth
noncomputable section
#check @native_original_exact_three
#check three_classes_of_minimum_counterexamples
#check sharp13_canonical_realization
#print axioms native_original_exact_three
#print axioms three_classes_of_minimum_counterexamples
#print axioms sharp13_realization
#print axioms sharp13_canonical_realization
#print axioms loss_one_types
#print axioms resource_growth_exact
#print axioms rich_seed_bowtie
#print axioms lift_arm
#print axioms lift_split
#print axioms canonical_config
#print axioms realizationIso

-- Positive: each concrete original witness has exactly one plain graph class.
theorem three_positive (i:Fin 3) :
    ∃! k:Fin 3,Nonempty (decode (graphAt i) ≃g decode (graphAt k)) :=
  three_classes_of_minimum_counterexamples.2.1 _ (native_witness i)

-- Negative: the three concrete representatives cannot be interchanged.
theorem negative01 : ¬Nonempty (decode (graphAt 0) ≃g decode (graphAt 1)) :=
  pairwise_noniso 0 1 (by decide)
theorem negative02 : ¬Nonempty (decode (graphAt 0) ≃g decode (graphAt 2)) :=
  pairwise_noniso 0 2 (by decide)
theorem negative12 : ¬Nonempty (decode (graphAt 1) ≃g decode (graphAt 2)) :=
  pairwise_noniso 1 2 (by decide)

-- Negative: two tests sharing a root cannot be a sharp thirteen-vertex graph.
theorem repeated_root_impossible (g:Graph 13) (q:Fin 4→Fin 13)
    (ha:AdmissibleT g (marksQ q)) (hm:MinimalT g (marksQ q)) (hh:(High g).card=5) :
    q 0≠q 1 := by
  obtain ⟨C,⟨R⟩⟩:=sharp13_realization g q ha hm hh
  exact fun h=> (by decide: (0:Fin 4)≠1) (realized_root_inj R h)

-- Negative: a split with all four arms cannot fit thirteen vertices.
theorem bad_split_size (g:Graph 13) (q:Fin 4→Fin 13) (C:Config)
    (hs:C.split=true) (ha:(arms C).card=4) : ¬ Nonempty (Realization g q C) := by
  rintro ⟨R⟩
  rcases sharp13_arm_count R with h|h
  · simp [hs] at h
  · omega

#print axioms three_positive
#print axioms negative01
#print axioms negative02
#print axioms negative12
#print axioms repeated_root_impossible
#print axioms bad_split_size
end
end LovaszMin.ExactFiveGrowth.Audit
