/- Uncompiled. Exact finite removal accounting; no search over paths. -/
import FCLovaszMultipartiteConnectivity

namespace FCLovaszMultipartite
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem outside_rem_card (c : V → I) (i : I) (D : Finset V) :
    (outside (fun v : ↥((D : Set V)ᶜ) => c v.val) i).card =
      (outside c i \ D).card := by
  let e : (↥((D : Set V)ᶜ)) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (outside (fun v : ↥((D : Set V)ᶜ) => c v.val) i).map e =
      outside c i \ D := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,x.property⟩
    · intro hv
      have hp := mem_sdiff.mp hv
      exact mem_map.mpr ⟨⟨v,hp.2⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp.1).2⟩,rfl⟩
  rw [← he,card_map]

theorem deletion_upper (c : V → I) (D : Finset V) (k r : ℕ)
    (hD : D.card ≤ r) (hn : k+r < Fintype.card V)
    (hout : ∀ i, k+r ≤ (outside c i).card) :
    IsKConnected ((partGraph c).induce ((D : Set V)ᶜ)) k := by
  apply (exact_after_removal c D k).mpr
  refine ⟨?_,?_⟩
  · rw [rem_card]
    omega
  · intro i
    rw [outside_rem_card,card_sdiff]
    have hi : (D ∩ outside c i).card ≤ D.card := card_le_card inter_subset_left
    have := hout i
    omega

theorem deletion_obstruction (c : V → I) (D A : Finset V) (i : I) (k : ℕ)
    (hA : A ⊆ outside c i) (hAD : A ⊆ D)
    (hsize : (outside c i).card < k + A.card) :
    ¬ IsKConnected ((partGraph c).induce ((D : Set V)ᶜ)) k := by
  intro h
  have h1 := ((exact_after_removal c D k).mp h).2 i
  rw [outside_rem_card,card_sdiff] at h1
  have h2 : A.card ≤ (D ∩ outside c i).card :=
    card_le_card (fun _ hm => mem_inter.mpr ⟨hAD hm,hA hm⟩)
  have h3 : 0 < k := by
    have := card_le_card hA
    omega
  omega

-- Every nontrivial same-part walk contains an outside vertex.
theorem outside_mem_walk {c : V → I} {x y : V} (hne : x≠y)
    (P : (partGraph c).Walk x y) :
    ∃ z ∈ P.support, c z≠c x := by
  cases P with
  | nil => exact False.elim (hne rfl)
  | @cons _ z _ h T =>
    exact ⟨z,by simp, h.symm⟩

-- General criterion for any walk between these two same-part endpoints.
-- In K_{2,k,k}, for each possible outside z use the other large part as i.
theorem no_removable_walk {c : V → I} {x y : V} (hne : x≠y)
    (hxy : c x=c y) (k : ℕ)
    (hcut : ∀ z, c z≠c x → ∃ i, c x≠i ∧ c y≠i ∧ c z≠i ∧
      (outside c i).card ≤ k+2)
    (P : (partGraph c).Walk x y) :
    ¬ IsKConnected ((partGraph c).induce ((P.support.toFinset : Set V)ᶜ)) k := by
  obtain ⟨z,hz,hcz⟩ := outside_mem_walk hne P
  obtain ⟨i,hxi,hyi,hzi,hsize⟩ := hcut z hcz
  have hzx : z≠x := fun e => hcz (congrArg c e)
  have hzy : z≠y := fun e => hcz ((congrArg c e).trans hxy.symm)
  let A : Finset V := {x,y,z}
  have hcard : A.card=3 := by simp [A,hne,hzx.symm,hzy.symm]
  have hA : A ⊆ outside c i := by
    intro v hv
    simp only [A,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    all_goals simp [outside, *]
  have hAD : A ⊆ P.support.toFinset := by
    intro v hv
    simp only [A,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    all_goals simp [*]
  exact deletion_obstruction c P.support.toFinset A i k hA hAD (by omega)

end FCLovaszMultipartite
