import IARBinary22Terminal
namespace IARBinary22
theorem old_seed_safe : SafeAfter 0 (seed 0) := by
  intro l hl k
  exact seed_cross 0 l k (Ne.symm hl)
theorem old_seed_dist_ten : dist (candidate 0 0) (codeword 1 0) = 10 := by decide +kernel
theorem replacement_seed_nodup : ∀ j : Oct, ∀ h k : Oct, h ≠ k →
    dist (codeword j h) (codeword j k) ≥ 10 := by decide +kernel
#print axioms dot_add
#print axioms projection_cover
#print axioms bucket_near
#print axioms seed_cross
#print axioms normalize
#print axioms witness_good
#print axioms fixed_coset_replacement_iff
#print axioms replacement_seed_nodup
#print axioms old_seed_dist_ten
end IARBinary22
