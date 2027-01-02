import Q810CounterexampleCavityMass
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp

namespace Q810.Counterexample
open Finset
open scoped BigOperators

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

theorem cavity_avg_add (U : Finset X) (f g : Finset X → ℚ) :
    avg U (fun S => f S + g S) = avg U f + avg U g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem cavity_avg_le (U : Finset X) (f g : Finset X → ℚ)
    (h : ∀ S ∈ U.powerset, f S ≤ g S) : avg U f ≤ avg U g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (pow_nonneg (by norm_num) _)

theorem cavity_avg_sum (U : Finset X) (I : Finset ι) (f : ι → Finset X → ℚ) :
    avg U (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, avg U (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

theorem avg_subset_indicator {T U : Finset X} (h : T ⊆ U) :
    avg U (fun S => if T ⊆ S then 1 else 0) = (1/2 : ℚ)^T.card := by
  classical
  have he : U.powerset.filter (fun S => T ⊆ S) =
      (U \ T).powerset.image (fun S => S ∪ T) := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_image]
    constructor
    · rintro ⟨hs,ht⟩
      refine ⟨S \ T,?_,?_⟩
      · intro x hx
        have hh := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hs hh.1,hh.2⟩
      · ext x
        simp only [Finset.mem_union,Finset.mem_sdiff]
        constructor
        · intro hx
          rcases hx with ⟨hx,_⟩ | hx
          · exact hx
          · exact ht hx
        · intro hx
          by_cases hh : x ∈ T
          · exact Or.inr hh
          · exact Or.inl ⟨hx,hh⟩
    · rintro ⟨S',hs,rfl⟩
      exact ⟨Finset.union_subset
        (fun x hx => (Finset.mem_sdiff.mp (hs hx)).1) h,Finset.subset_union_right⟩
  have hinj : Set.InjOn (fun S : Finset X => S ∪ T) ↑((U \ T).powerset) := by
    intro S hS S' hS' hh
    change S ∪ T = S' ∪ T at hh
    have hs := Finset.mem_powerset.mp hS
    have hs' := Finset.mem_powerset.mp hS'
    ext x
    constructor
    · intro hx
      have hn := (Finset.mem_sdiff.mp (hs hx)).2
      have hx' : x ∈ S ∪ T := Finset.mem_union.mpr (Or.inl hx)
      rw [hh] at hx'
      exact (Finset.mem_union.mp hx').resolve_right hn
    · intro hx
      have hn := (Finset.mem_sdiff.mp (hs' hx)).2
      have hx' : x ∈ S' ∪ T := Finset.mem_union.mpr (Or.inl hx)
      rw [← hh] at hx'
      exact (Finset.mem_union.mp hx').resolve_right hn
  unfold avg
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he,Finset.card_image_of_injOn hinj,Finset.card_powerset,Finset.card_sdiff_of_subset h]
  push_cast
  have hc := Nat.sub_add_cancel (Finset.card_le_card h)
  calc
    (2:ℚ)^(U.card-T.card)/(2:ℚ)^U.card =
        (2:ℚ)^(U.card-T.card)/((2:ℚ)^(U.card-T.card)*(2:ℚ)^T.card) := by
      rw [← pow_add,hc]
    _ = (1/2:ℚ)^T.card := by
      rw [div_pow]
      simp only [one_pow]
      have hn : (2:ℚ)^(U.card-T.card) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hn' : (2:ℚ)^T.card ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp

theorem cluster_card_sum (a : Arc) (h : ℕ) (S : Finset (List BaseV)) :
    ((cluster h a S).card : ℚ) =
      ∑ p ∈ nodes h a, if prefixSet p ⊆ S then 1 else 0 := by
  classical
  have he : cluster h a S = (nodes h a).filter (fun p => prefixSet p ⊆ S) := by
    ext p
    simp [cluster,openPath_iff_prefix_subset]
  rw [he,← Finset.sum_filter]
  simp

theorem avg_cluster (a : Arc) (h : ℕ) :
    avg ((nodes h a).erase []) (fun S => ((cluster h a S).card : ℚ)) =
      pathMass h a := by
  simp_rw [cluster_card_sum,cavity_avg_sum]
  unfold pathMass
  apply Finset.sum_congr rfl
  intro p hp
  rw [avg_subset_indicator (prefix_subset_nodes hp),prefix_card]

noncomputable def conditionalMass (h : ℕ) (a : Arc) (q : List BaseV) : ℚ :=
  ∑ p ∈ nodes h a, (1/2 : ℚ)^((prefixSet p \ prefixSet q).card)

theorem avg_cluster_on_path (a : Arc) (h : ℕ) {q : List BaseV} (hq : q ∈ nodes h a) :
    avg ((nodes h a).erase []) (fun S =>
      if q ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0) =
      (1/2 : ℚ)^q.length * conditionalMass h a q := by
  classical
  have hpw (S : Finset (List BaseV)) :
      (if q ∈ cluster h a S then ((cluster h a S).card : ℚ) else 0) =
        ∑ p ∈ nodes h a, if prefixSet p ∪ prefixSet q ⊆ S then (1:ℚ) else 0 := by
    by_cases hs : prefixSet q ⊆ S
    · have hqs : q ∈ cluster h a S := Finset.mem_filter.mpr
        ⟨hq,(openPath_iff_prefix_subset S q).mpr hs⟩
      rw [if_pos hqs,cluster_card_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have he : prefixSet p ∪ prefixSet q ⊆ S ↔ prefixSet p ⊆ S :=
        ⟨fun hh => Finset.subset_union_left.trans hh,fun hh => Finset.union_subset hh hs⟩
      simp only [he]
    · have hqs : q ∉ cluster h a S := by
        intro hp
        exact hs ((openPath_iff_prefix_subset S q).mp (Finset.mem_filter.mp hp).2)
      rw [if_neg hqs]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      apply if_neg
      intro hh
      exact hs (Finset.subset_union_right.trans hh)
  simp_rw [hpw,cavity_avg_sum]
  rw [conditionalMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [avg_subset_indicator (Finset.union_subset
    (prefix_subset_nodes hp) (prefix_subset_nodes hq))]
  have he : (prefixSet p \ prefixSet q) ∪ prefixSet q = prefixSet p ∪ prefixSet q := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (⟨hp,_⟩ | hq')
      · exact Or.inl hp
      · exact Or.inr hq'
    · rintro (hp | hq')
      · by_cases hq'' : x ∈ prefixSet q
        · exact Or.inr hq''
        · exact Or.inl ⟨hp,hq''⟩
      · exact Or.inr hq'
  have hc : (prefixSet p ∪ prefixSet q).card =
      (prefixSet p \ prefixSet q).card + q.length := by
    have hd : Disjoint (prefixSet p \ prefixSet q) (prefixSet q) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp hx).2 hy
    rw [← he,Finset.card_union_of_disjoint hd,prefix_card]
  rw [hc,pow_add,mul_comm]

end Q810.Counterexample
