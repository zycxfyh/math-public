import MonicTrain
import SharpFamily
namespace PositiveQuadratic
theorem chain_principal_twos (n k : ℕ) (i : Fin n) :
    ((chainSystem n).principal (fun _ => 2) k).2 i = (2 : ℚ) ^ (min k i.val + 1) := by
  induction k generalizing i with
  | zero => simp [System.principal]
  | succ k ih =>
    by_cases hz : i.val=0
    · rw [chain_principal_first n (k+1) (fun _ => 2) i hz]
      simp [hz]
    · rw [chain_principal_succ,if_neg hz,ih]
      have hmin : min (k+1) i.val = min k (predIndex i).val + 1 := by
        simp only [predIndex]
        omega
      rw [hmin]; simp only [pow_succ]

/-- Rank uses positive principal-power indexing: this predicate has top
    power m+1, since principal u 0 = (1,u). -/
def PrincipalMonic (n m : ℕ) (c : ℕ → ℚ) : Prop :=
  ∀ u : Fin n → ℚ, (chainSystem n).principal u m +
    ∑ k ∈ Finset.range m, c k • (chainSystem n).principal u k = 0

theorem chain_principal_rank_lower (n m : ℕ) (hn : 0 < n) (c : ℕ → ℚ)
    (h : PrincipalMonic n m c) : n ≤ m := by
  by_contra! hm
  by_cases hm0 : m = 0
  · have hh := congrArg Prod.fst (h (fun _ => 2))
    subst m
    simp [System.principal] at hh
  · let i : Fin n := ⟨m,hm⟩
    let j : Fin n := ⟨m-1,by omega⟩
    let L : BaricSpace (Fin n) →ₗ[ℚ] ℚ :=
      { toFun := fun z => z.2 i - z.2 j
        map_add' := by intro a b; change (a.2 i+b.2 i)-(a.2 j+b.2 j) = _; ring
        map_smul' := by intro a b; change a*b.2 i-a*b.2 j = a*(b.2 i-b.2 j); ring }
    have eqL (k : ℕ) : L ((chainSystem n).principal (fun _ => 2) k) =
        (2 : ℚ)^(min k m+1) - 2^(min k (m-1)+1) := by
      change ((chainSystem n).principal (fun _ => 2) k).2 i -
        ((chainSystem n).principal (fun _ => 2) k).2 j = _
      rw [chain_principal_twos,chain_principal_twos]
    have below (k : ℕ) (hk : k ∈ Finset.range m) :
        c k • L ((chainSystem n).principal (fun _ => 2) k) = 0 := by
      rw [eqL]
      have hkm := Finset.mem_range.mp hk
      rw [min_eq_left (by omega),min_eq_left (by omega)]
      simp
    have hh := congrArg L (h (fun _ => 2))
    simp only [map_add,map_sum,map_smul,map_zero] at hh
    rw [Finset.sum_eq_zero below,add_zero,eqL,min_self,min_eq_right (by omega)] at hh
    have hk : m-1+1 = m := by omega
    rw [hk,pow_succ] at hh
    have hp : (0 : ℚ) < 2^m := by positivity
    linarith

theorem chain_principal_rank_exact (n : ℕ) (hn : 0<n) :
    (∃ c, PrincipalMonic n n c) ∧ ∀ m c, PrincipalMonic n m c → n≤m := by
  constructor
  · refine ⟨fun k => if k=n-1 then -1 else 0,?_⟩
    intro u
    have hz : n-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (n-1) (by intro b hb hne; simp [hne]) (by intro h; exact (h hz).elim)]
    simp [chain_principal_identity n hn u]
  · exact fun m c h => chain_principal_rank_lower n m hn c h
#print axioms chain_principal_twos
#print axioms chain_principal_rank_lower
#print axioms chain_principal_rank_exact
end PositiveQuadratic


