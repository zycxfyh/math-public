import HLOrbitGridOriginal

/- Independent import of the newly qualified core and literal original terminal.
   Positive dimension-one control is the same explicit encoder, not a weaker model. -/
namespace HLHalf.GridAudit
open HLHalf.Fiber HLHalf.GridOriginal

def oneColumnCoding : Coding 1 where
  f := HLHalf.encodeNat
  length_f := fun xs hx => (HLHalf.encodeNat_length xs).trans hx
  preserves_sum := by
    intro xs hx
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
    have hh := congrArg (List.map Prod.fst) (HLHalf.one_actual_code a)
    simpa [HLHalf.natCode,HLHalf.oneCode,sums,List.map_map,Function.comp_def] using hh
  orbit_exact := fun xs ys _ _ => HLHalf.encodeNat_eq_iff_rows xs ys
  onto := HLHalf.fixed_length_surj 1

theorem one_column_forward : ∀ xs ys, xs.length=1 → ys.length=1 →
    HLHalf.natOutDist (oneColumnCoding.f xs) (oneColumnCoding.f ys) ≤
      2 * HLHalf.quotDist xs ys := by
  intro xs ys hx hy
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hy
  exact (HLHalf.n1_actual_two_bounds a b).1

theorem one_column_reverse : ∀ xs ys, xs.length=1 → ys.length=1 →
    HLHalf.quotDist xs ys ≤
      2 * HLHalf.natOutDist (oneColumnCoding.f xs) (oneColumnCoding.f ys) := by
  intro xs ys hx hy
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hy
  exact (HLHalf.n1_actual_two_bounds a b).2

theorem one_column_full_coding :
    ∃ c : Coding 1,
      (∀ xs ys, xs.length=1 → ys.length=1 →
        HLHalf.natOutDist (c.f xs) (c.f ys) ≤ 2 * HLHalf.quotDist xs ys) ∧
      (∀ xs ys, xs.length=1 → ys.length=1 →
        HLHalf.quotDist xs ys ≤ 2 * HLHalf.natOutDist (c.f xs) (c.f ys)) :=
  ⟨oneColumnCoding,one_column_forward,one_column_reverse⟩

#check HLHalf.GridLift.finite_grid_obstruction
#check HLHalf.GridNoGo.no_positive_orbit_orthant
#check HLHalf.GridOriginal.no_two_sided_list_coding
#print axioms HLHalf.GridLift.edgeLift_spec
#print axioms HLHalf.GridLift.same_fiber_close
#print axioms HLHalf.GridLift.rowLift_hit
#print axioms HLHalf.GridLift.rowLift_step
#print axioms HLHalf.GridLift.finite_grid_obstruction
#print axioms HLHalf.GridAffine.l1_axes
#print axioms HLHalf.GridAffine.axes_zero
#print axioms HLHalf.GridAffine.axes_neg
#print axioms HLHalf.GridAffine.axisPath_zero
#print axioms HLHalf.GridAffine.axisPath_end
#print axioms HLHalf.GridAffine.axisPath_norm
#print axioms HLHalf.GridAffine.axisPath_step
#print axioms HLHalf.GridAffine.axisPath_end_ne
#print axioms HLHalf.GridAffine.blend_zero
#print axioms HLHalf.GridAffine.blend_one
#print axioms HLHalf.GridAffine.blend_same
#print axioms HLHalf.GridAffine.blend_nonneg
#print axioms HLHalf.GridAffine.blend_norm
#print axioms HLHalf.GridAffine.blend_horiz
#print axioms HLHalf.GridAffine.blend_vert
#print axioms HLHalf.GridAffine.self_neg_l1
#print axioms HLHalf.GridNoGo.no_positive_orbit_orthant
#print axioms HLHalf.GridNoGo.no_two_sided_coding_with_mesh
#print axioms HLHalf.GridOriginal.reciprocalMesh_pos
#print axioms HLHalf.GridOriginal.reciprocalMesh_le_one
#print axioms HLHalf.GridOriginal.reciprocalMesh_tendsto
#print axioms HLHalf.GridOriginal.no_two_sided_vector_code
#print axioms HLHalf.GridOriginal.no_two_sided_list_coding
#print axioms HLHalf.GridAudit.oneColumnCoding
#print axioms HLHalf.GridAudit.one_column_forward
#print axioms HLHalf.GridAudit.one_column_reverse
#print axioms HLHalf.GridAudit.one_column_full_coding
end HLHalf.GridAudit
