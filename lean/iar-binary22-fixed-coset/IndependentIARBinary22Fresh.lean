import IARBinary22Audit
namespace IARBinary22

theorem fresh_original_contract (j : Oct) (x : Word) :
    (∀ l : Oct, l ≠ j → ∀ h : Oct, 10 ≤ dist x (codeword l h)) ↔
      ∃ h : Oct, x = codeword j h := fixed_coset_replacement_iff j x

theorem fresh_external_excluded (j : Oct) (x : Word)
    (h : ¬ ∃ k : Oct, x = codeword j k) : ¬ SafeAfter j x :=
  fun hs => h ((fixed_coset_replacement_iff j x).mp hs)

theorem fresh_retained_unmutated : dist (candidate 0 0) (codeword 1 0) = 10 :=
  old_seed_dist_ten

#print axioms dot_add
#print axioms shift_inv
#print axioms shift_dist
#print axioms safe_shift
#print axioms pos_cover
#print axioms projection_cover
#print axioms bucket_match
#print axioms hset_card
#print axioms cross_half
#print axioms other_sum
#print axioms metric_bit
#print axioms bucket_near
#print axioms safe_match
#print axioms comb_spec
#print axioms relative_shift
#print axioms slot_spec
#print axioms bits_cover
#print axioms residual_complete
#print axioms normalize
#print axioms residual_zero
#print axioms candidate_zero
#print axioms seed_cross
#print axioms cert0
#print axioms cert1
#print axioms cert2
#print axioms cert3
#print axioms cert4
#print axioms cert5
#print axioms cert6
#print axioms cert7
#print axioms witness_good
#print axioms safe_code
#print axioms fixed_coset_replacement_iff
#print axioms old_seed_safe
#print axioms old_seed_dist_ten
#print axioms replacement_seed_nodup
#print axioms fresh_original_contract
#print axioms fresh_external_excluded
#print axioms fresh_retained_unmutated
end IARBinary22
