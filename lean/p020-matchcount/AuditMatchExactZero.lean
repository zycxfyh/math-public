import MatchExactZeroForce
import MatchExactZeroTournamentProof
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

theorem exists_exponent (m : Nat) : ∃ d, LeastExponent m d := by
  have hp : ∀ n : Nat, n≤2^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hh : 0<2^n := by positivity
      omega
  have h : ∃ d,m≤2^d := ⟨m,hp m⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro d hd
  exact Nat.lt_of_not_ge (Nat.find_min h hd)

theorem double_exponent {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) : LeastExponent (2*m) (d+1) := by
  refine ⟨?_,?_⟩
  · rw [pow_succ]
    have h:=hd.1
    omega
  · intro e he
    cases e with
    | zero => simp; omega
    | succ e =>
      rw [pow_succ]
      have h:=hd.2 e (by omega)
      omega

-- Candidate exact theorem specialized to the original selection output
-- and actual feasible path costs; no classical lower bound is imported.
theorem exact_rank2_ann0 {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) :
    Exact (target (by omega : 0<m)) (some 0) (2*m+d-2) := by
  refine ⟨balanced_upper hm d hd.1,?_⟩
  intro t ht hc
  obtain ⟨p,hp,hcost⟩:=exact_lower_candidate hm (double_exponent hm hd) t hc
  have hheight:=actualCost_le_height p t
  omega

theorem exact_rank2_ann0_paths {m d : Nat} (hm : 2≤m) (hd : LeastExponent m d) :
    PathExact (target (by omega : 0<m)) (some 0) (2*m+d-2) :=
  exact_path_model (by omega) (exact_rank2_ann0 hm hd)

theorem exact_rank2_ann0_m2 : PathExact (1:Key 2) (some 0) 3 := by
  have hd : LeastExponent 2 1 := by
    refine ⟨by decide,?_⟩
    intro d h
    have he : d=0 := by omega
    subst d
    decide
  exact exact_rank2_ann0_paths (by decide : 2≤2) hd

theorem exact_rank2_ann0_m3 : PathExact (1:Key 3) (some 0) 6 := by
  have hd : LeastExponent 3 2 := by
    refine ⟨by decide,?_⟩
    intro d h
    have he : d=0∨d=1 := by omega
    rcases he with rfl|rfl <;> decide
  exact exact_rank2_ann0_paths (by decide : 2≤3) hd

#print axioms exact_rank2_ann0
#print axioms exact_rank2_ann0_paths
#print axioms exact_rank2_ann0_m2
#print axioms exact_rank2_ann0_m3
end MatchingCount.RankTwo.AnnZero.ExactCandidate
