import IARBinary22Cert0
import IARBinary22Cert1
import IARBinary22Cert2
import IARBinary22Cert3

namespace IARBinary22
theorem witness_good (j : Oct) (u : Fin 128) (hu : u ≠ 0) :
    WitnessGood j u := by
  fin_cases j
  · exact cert0 u hu
  · exact cert1 u hu
  · exact cert2 u hu
  · exact cert3 u hu
  · exact cert4 u hu
  · exact cert5 u hu
  · exact cert6 u hu
  · exact cert7 u hu

theorem safe_code (j h : Oct) : SafeAfter j (codeword j h) := by
  intro l hl k
  change 10 ≤ dist (shift h (seed j)) (codeword l k)
  rw [shift_dist]
  exact seed_cross j l (hXor h k) (Ne.symm hl)

theorem fixed_coset_replacement_iff (j : Oct) (x : Word) :
    SafeAfter j x ↔ ∃ h : Oct, x = codeword j h := by
  constructor
  · intro hs
    obtain ⟨h,u,he⟩ := normalize hs
    have hsafe := safe_shift h hs
    rw [he] at hsafe
    have uz : u = 0 := by
      by_contra hu
      obtain ⟨hl,hd⟩ := witness_good j u hu
      exact Nat.not_lt_of_ge (hsafe (wLeader j u) hl (wShift j u)) hd
    subst u
    rw [candidate_zero] at he
    refine ⟨h,?_⟩
    calc
      x = shift h (shift h x) := (shift_inv h x).symm
      _ = codeword j h := by rw [he]; rfl
  · rintro ⟨h,rfl⟩
    exact safe_code j h

end IARBinary22
