/- STATIC DRAFT, not yet kernel-checked.
   Lift a permutation of integer contributions to a permutation of labelled
   coatoms, preserving all repeated weights and identities, not just values. -/
import Init
set_option autoImplicit false
namespace NCIHeight3

theorem liftMapPerm {α β : Type} (f : α → β) {xs : List α} {zs : List β}
    (p : (xs.map f).Perm zs) :
    ∃ ys : List α, xs.Perm ys ∧ ys.map f = zs := by
  induction zs generalizing xs with
  | nil =>
    have hmapnil : xs.map f = [] := p.eq_nil
    have hxs : xs = [] := by
      cases xs with
      | nil => rfl
      | cons a rest => simp at hmapnil
    subst xs
    exact ⟨[], List.Perm.refl [], rfl⟩
  | cons z zs ih =>
    have hz : z ∈ xs.map f := p.mem_iff.mpr (by simp)
    obtain ⟨a, ha, hfa⟩ := List.mem_map.mp hz
    obtain ⟨pref, suff, heq, _⟩ := List.eq_append_cons_of_mem ha
    let rest := pref ++ suff
    have hp : xs.Perm (a :: rest) := by
      rw [heq]
      exact List.perm_middle
    have htail : (rest.map f).Perm zs := by
      have hh := (hp.map f).symm.trans p
      simp only [List.map_cons, hfa] at hh
      exact hh.cons_inv
    obtain ⟨ys, hp', hmap⟩ := ih htail
    exact ⟨a :: ys, hp.trans (List.Perm.cons a hp'), by simp [hfa, hmap]⟩

#print axioms liftMapPerm
end NCIHeight3
