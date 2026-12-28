import MatchFullBlock

namespace MatchingCount.DistinctCharge

variable {E : Type*} [DecidableEq E]

def keys : List (Option E) → Finset E
  | [] => ∅
  | none :: xs => keys xs
  | some e :: xs => insert e (keys xs)

def kept (skip : E → Bool) : List (Option E) → Finset E
  | [] => ∅
  | none :: xs => kept skip xs
  | some e :: xs =>
      if skip e then kept skip xs else insert e (kept skip xs)

def dropped (skip : E → Bool) : List (Option E) → Nat
  | [] => 0
  | none :: xs => 1 + dropped skip xs
  | some e :: xs =>
      if skip e then 1 + dropped skip xs else dropped skip xs

theorem partition_budget (skip : E → Bool) (xs : List (Option E)) :
    (kept skip xs).card + dropped skip xs ≤ xs.length := by
  induction xs with
  | nil => simp [kept, dropped]
  | cons a xs ih =>
      cases a with
      | none =>
          simp only [kept, dropped, List.length_cons]
          omega
      | some e =>
          cases he : skip e with
          | false =>
              simp only [kept, dropped, he, Bool.false_eq_true, if_false,
                List.length_cons]
              have hc := Finset.card_insert_le (s := kept skip xs) (a := e)
              omega
          | true =>
              simp only [kept, dropped, he, if_true, List.length_cons]
              omega

theorem keys_eq_kept (xs : List (Option E)) :
    keys xs = kept (fun _ => false) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases a <;> simp [keys, kept, ih]

theorem keys_subset_insert_kept (e : E) (xs : List (Option E)) :
    keys xs ⊆ insert e (kept (fun x => decide (x = e)) xs) := by
  induction xs with
  | nil => simp [keys, kept]
  | cons a xs ih =>
      cases a with
      | none => simpa [keys, kept] using ih
      | some f =>
          by_cases h : f = e
          · subst f
            simp only [keys, kept, decide_true, if_true]
            intro x hx
            rcases Finset.mem_insert.mp hx with hxe | hx
            · exact Finset.mem_insert.mpr (Or.inl hxe)
            · exact ih hx
          · intro x hx
            simp only [keys] at hx
            simp only [kept, h, decide_false, Bool.false_eq_true, if_false]
            rcases Finset.mem_insert.mp hx with hxf | hx
            · exact Finset.mem_insert.mpr (Or.inr
                (Finset.mem_insert.mpr (Or.inl hxf)))
            · rcases Finset.mem_insert.mp (ih hx) with hxe | hkeep
              · exact Finset.mem_insert.mpr (Or.inl hxe)
              · exact Finset.mem_insert.mpr (Or.inr
                  (Finset.mem_insert.mpr (Or.inr hkeep)))

theorem drop_eq_none_count (xs : List (Option E)) :
    dropped (fun _ => false) xs = xs.count none := by
  induction xs with
  | nil => simp [dropped]
  | cons a xs ih =>
      cases a <;> simp [dropped, ih, Nat.add_comm]

theorem drop_eq_double_count (e : E) (xs : List (Option E)) :
    dropped (fun x => decide (x = e)) xs =
      xs.count none + xs.count (some e) := by
  induction xs with
  | nil => simp [dropped]
  | cons a xs ih =>
      cases a with
      | none => simp [dropped, ih]; omega
      | some f =>
          by_cases h : f = e
          · subst f
            simp [dropped, ih]
            omega
          · simp [dropped, ih, h, Ne.symm h]

theorem budget_two_internal (xs : List (Option E))
    (h : 2 ≤ xs.count none) :
    (keys xs).card + 2 ≤ xs.length := by
  have H := partition_budget (fun _ : E => false) xs
  rw [← keys_eq_kept, drop_eq_none_count] at H
  omega

theorem budget_internal_duplicate (e : E) (xs : List (Option E))
    (hi : 1 ≤ xs.count none) (he : 2 ≤ xs.count (some e)) :
    (keys xs).card + 2 ≤ xs.length := by
  have H := partition_budget (fun x => decide (x = e)) xs
  rw [drop_eq_double_count] at H
  have hc₁ := Finset.card_le_card (keys_subset_insert_kept e xs)
  have hc₂ := Finset.card_insert_le
      (s := kept (fun x => decide (x = e)) xs) (a := e)
  omega

end MatchingCount.DistinctCharge
