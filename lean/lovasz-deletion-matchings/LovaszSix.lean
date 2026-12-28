import LovaszFiniteLogic
namespace LovaszMin

/-- No singleton deletion from six vertices has a pairing. This
checks only six small lists of five-vertex pair partitions, not
the 15^3 possible graphs. The already-proved completeness theorem
ensures it excludes any actual perfect matching. -/
theorem no_six_singleton_maps (v : Fin 6) :
    (allMatchingMaps (some v)).length = 0 := by
  have h : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by
    rcases v with ⟨i,hi⟩
    have hh : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hh with h | h | h | h | h | h <;> subst i <;> simp
  rcases h with h | h | h | h | h | h <;> subst v <;> decide +kernel

theorem no_six_singleton (g : Graph 6) (v : Fin 6) :
    ¬ Perfect g (some v) := by
  rintro ⟨m,hm⟩
  have h := allMatchingMaps_complete hm
  have he := List.length_eq_zero_iff.mp (no_six_singleton_maps v)
  rw [he] at h
  simp at h

theorem six_excluded (g : Graph 6) (ds : Fin 3 → Option (Fin 6))
    (ha : Admissible g ds) (hmin : Minimal g ds) : ¬ Violates g := by
  have hd (i : Fin 3) : ds i = none := by
    cases he : ds i with
    | none => rfl
    | some v => exact False.elim (no_six_singleton g v (he ▸ ha i))
  obtain ⟨m,hm⟩ := ha 0
  have hm' : Matching g none m := by simpa [hd 0] using hm
  have hms : ∀ i, Matching g (ds i) ((fun _ : Fin 3 => m) i) := by
    intro i
    simpa [hd i] using hm'
  have hpartner (a b : Fin 6) (he : g.adj a b = true) : m a = b := by
    obtain ⟨i,hi⟩ := chosen_matchings_cover hmin (fun _ => m) hms a b he
    rcases hi with h | h
    · exact h
    · have hv := (hm'.2 b (by simp)).2.1
      rw [h] at hv
      exact hv
  have hdeg (a : Fin 6) : degree g a ≤ 1 := by
    rw [degree,List.countP_eq_length_filter]
    have hs : (List.finRange 6).filter (g.adj a) ⊆ [m a] := by
      intro b hb
      have he := (List.mem_filter.mp hb).2
      simp [hpartner a b he]
    have hn : ((List.finRange 6).filter (g.adj a)).Nodup := (finRange_nodup 6).filter (g.adj a)
    have h := List.Nodup.length_le_of_subset hn hs
    simpa using h
  rintro ⟨a,b,_,ha,_⟩
  have hl := hdeg a
  omega
#print axioms no_six_singleton_maps
#print axioms six_excluded
end LovaszMin
