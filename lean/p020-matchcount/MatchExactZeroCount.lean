import AuditMatchAnnZero
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

-- A target exponent L is minimal; no reliance on an evaluated log function.
def LeastExponent (n L : Nat) : Prop := n ≤ 2^L ∧ ∀ d<L, 2^d<n

theorem exponent_lower {n L d : Nat} (h : LeastExponent n L) (hd : n≤2^d) : L≤d := by
  by_contra hn
  exact (not_lt_of_ge hd) (h.2 d (by omega))

theorem even_power_round {m d : Nat} (hm : 2≤m) (h : 2*m-1 ≤ 2^d) : 2*m≤2^d := by
  cases d with
  | zero => simp at h; omega
  | succ d => rw [pow_succ] at h ⊢; omega

theorem positive_product_sum {a b : Nat} (ha : 0<a) (hb : 0<b) : a+b-1≤a*b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  simp only [Nat.succ_eq_add_one]
  rw [Nat.add_mul,Nat.mul_add]
  omega

theorem two_root_degree {m L a b u v : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (ha : 0<a) (hb : 0<b) (hs : a+b=2*m) (hu : a≤2^u) (hv : b≤2^v) : L≤u+v := by
  apply exponent_lower hL
  apply even_power_round hm
  have hprod := positive_product_sum ha hb
  rw [hs] at hprod
  rw [pow_add]
  exact hprod.trans (Nat.mul_le_mul hu hv)

theorem one_root_short {m L d e clean : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (hw : 2*m≤2^d) (hclean : d≤clean+e+1)
    (hshort : 2*m-1+e<2*m+L-3) : 2≤clean := by
  have hl:=exponent_lower hL hw
  omega

theorem mate_roots_short {m L a b u v e clean : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (ha : 0<a) (hb : 0<b) (hs : a+b=2*m) (hu : a≤2^u) (hv : b≤2^v)
    (hclean : u+v≤clean+e) (hshort : 2*m-2+e<2*m+L-3) : 2≤clean := by
  have hl:=two_root_degree hm hL ha hb hs hu hv
  omega

-- One comparison adds at most a single loser to the dirty set, even if it
-- repeats a comparison or is a self query. Counting only distinct damage
-- therefore cannot exceed the number of extra comparisons.
theorem dirty_card_le {m : Nat} (xs : List (Option (Key m))) : (xs.filterMap id).toFinset.card≤xs.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le id xs)

#print axioms two_root_degree
#print axioms one_root_short
#print axioms mate_roots_short
#print axioms dirty_card_le
end MatchingCount.RankTwo.AnnZero.ExactCandidate
