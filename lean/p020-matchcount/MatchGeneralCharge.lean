import MatchDistinctCharge

namespace MatchingCount.GeneralCharge

variable {K : Type*} [DecidableEq K]

/-- Rank injectivity used in actual order adapter, not needed for this
generic charge function. For a self/equal-rank query assign no label. -/
def charge (rank : K → Nat) (k : Nat) (p : K × K) : Option K :=
  if rank p.1 < rank p.2 then
    if rank p.2 < k then some p.1 else some p.2
  else if rank p.2 < rank p.1 then
    if rank p.1 < k then some p.2 else some p.1
  else none

theorem charge_top {rank : K → Nat} {k : Nat} {x y : K}
    (hxy : rank x < rank y) (hy : rank y < k) :
    charge rank k (x,y) = some x ∧ charge rank k (y,x) = some x := by
  have hyx : ¬ rank y < rank x := Nat.not_lt_of_ge (Nat.le_of_lt hxy)
  simp [charge, hxy, hy, hyx]

theorem charge_outside {rank : K → Nat} {k : Nat} {x y : K}
    (hxy : rank x < rank y) (hy : k ≤ rank y) :
    charge rank k (x,y) = some y ∧ charge rank k (y,x) = some y := by
  have hyx : ¬ rank y < rank x := Nat.not_lt_of_ge (Nat.le_of_lt hxy)
  have hky : ¬ rank y < k := Nat.not_lt_of_ge hy
  simp [charge, hxy, hky, hyx]

theorem keys_mem_of_list_mem {xs : List (Option K)} {x : K}
    (h : some x ∈ xs) : x ∈ MatchingCount.DistinctCharge.keys xs := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
      cases z with
      | none =>
          simpa [MatchingCount.DistinctCharge.keys] using
            ih (by simpa using h)
      | some y =>
          simp only [List.mem_cons, Option.some.injEq] at h
          simp only [MatchingCount.DistinctCharge.keys, Finset.mem_insert]
          rcases h with hxy | htail
          · exact Or.inl hxy
          · exact Or.inr (ih htail)

theorem charge_budget (rank : K → Nat) (k : Nat) (trace : List (K × K))
    (T O : Finset K) (hd : Disjoint T O)
    (hcover : ∀ x ∈ T ∪ O, some x ∈ trace.map (charge rank k)) :
    T.card + O.card ≤ trace.length := by
  let xs := trace.map (charge rank k)
  have hs : T ∪ O ⊆ MatchingCount.DistinctCharge.keys xs := by
    intro x hx
    exact keys_mem_of_list_mem (hcover x hx)
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  have hb := MatchingCount.DistinctCharge.partition_budget
    (fun _ : K => false) xs
  rw [← MatchingCount.DistinctCharge.keys_eq_kept] at hb
  have hl : xs.length = trace.length := by simp [xs]
  omega

end MatchingCount.GeneralCharge
