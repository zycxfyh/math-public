import IMM28EndLocalization
set_option autoImplicit false
namespace IMM28.GeneralRank.IndependentAudit
#check original_problem_9_2_arbitrary_rank
#check at_most_d_not_rigid
#check canonical_rigidity
#check exact_free_generator_rank
#check induced_range_characterization
#check endTail_localized
#check native_end_localization_deficit
#check end_comparison_commutes
#check end_comparison_unique

/-- The sum constraint is genuinely essential even if every coordinate
    hyperplane is retained; no computed sample is substituted. -/
theorem omit_sum_not_rigid (k:Type)[Field k](d:Nat)(hd:2≤d):
    ∃ A:E k d→ₗ[k] E k d,(∀ i:Fin d,Preserves A (coordinate i))∧¬IsScalar A:=
  at_most_d_not_rigid hd le_rfl coordinate

/-- The d≥2 hypothesis is essential for non-scalar obstructions. -/
theorem rank_one_all_scalar (k:Type)[Field k](A:E k 1→ₗ[k] E k 1):
    IsScalar A:=by
  let c:=A (axis 0) 0
  refine ⟨c,?_⟩
  intro x
  have hx:x=x 0 • (axis (k:=k) 0):=by
    funext i
    fin_cases i
    simp [axis_apply]
  have ht : A x=x 0 • A (axis 0):=by nth_rw 1 [hx]; rw [map_smul]
  funext i
  fin_cases i
  rw [ht]
  change x 0 * c=c*x 0
  exact mul_comm _ _

theorem no_deficit_rank_one (k:Type)[Field k]:
    Function.Surjective (scalarEmbedding k 1):=by
  intro A
  obtain ⟨c,hc⟩:=rank_one_all_scalar k A
  exact ⟨c,LinearMap.ext (fun x=>(hc x).symm)⟩

theorem binary_rank3_deficit :
    Module.finrank (ZMod 2)
      ((E (ZMod 2) 3→ₗ[ZMod 2] E (ZMod 2) 3) ⧸ (scalarEmbedding (ZMod 2) 3).range)=8 := by
  rw [scalar_image_codim (ZMod 2) 3 (by decide)]

theorem binary_rank4_deficit :
    Module.finrank (ZMod 2)
      ((E (ZMod 2) 4→ₗ[ZMod 2] E (ZMod 2) 4) ⧸ (scalarEmbedding (ZMod 2) 4).range)=15 := by
  rw [scalar_image_codim (ZMod 2) 4 (by decide)]

#print axioms original_problem_9_2_arbitrary_rank
#print axioms native_end_localization_deficit
#print axioms exact_free_generator_rank
#print axioms at_most_d_not_rigid
#print axioms omit_sum_not_rigid
#print axioms rank_one_all_scalar
#print axioms no_deficit_rank_one
#print axioms binary_rank3_deficit
#print axioms binary_rank4_deficit
end IMM28.GeneralRank.IndependentAudit
