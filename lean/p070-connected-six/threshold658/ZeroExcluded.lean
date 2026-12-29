/- MIT. Copyright (c) 2026 Repository contributors. See LICENSE.
   Derived from threshold648-mod3/Conjectures/ConnectedEdgePartitions/SkeletonExcluded.lean by derive646.py. -/
import ZeroSkeleton

namespace ConnectedEdgePartitions.ModZero
open Finset Horton ZeroTable

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem interior_two_links_one_internal : ∀ (i : Fin 4) (c : Fin 108) (k l : Fin 3),
    rel i (labC c) ≠ 0 → k ≠ l →
    rel i (labA (nb c k)) ≠ 0 ∨ rel i (labA (nb c l)) ≠ 0 := by decide +kernel

theorem outside_pair : ∀ i : Fin 4,
    rel i (labC (if i = 0 then 27 else 0)) = 0 ∧
    rel i (labC (if i = 0 then 28 else 1)) = 0 ∧
    (if i = 0 then (27 : Fin 108) else 0) ≠ (if i = 0 then 28 else 1) := by decide +kernel

variable {F : Fin 108 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]

set_option maxRecDepth 2000 in
/-- Each of the four copies contains a vertex whose degree in `F` is not two. -/
theorem copy_exception_excluding
    (E : Finset (Fin 108)) (hE : #E ≤ 1)
    (hEL : ∀ c ∈ E, ∃ k l : Fin 3, k ≠ l ∧ F c k ∧ F c l ∧
      degA nb F (nb c k) = 1 ∧ degA nb F (nb c l) = 1)
    (hF : ∀ (TA TC : Fin 108 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', c ∉ E → c' ∉ E → TC c → TC c') (i : ℕ) (hi : i < 4) :
    (∃ a : Fin 108, rel i (labA a) ≠ 0 ∧ degA nb F a ≠ 2) ∨
      ∃ c : Fin 108, rel i (labC c) ≠ 0 ∧ degC F c ≠ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hC⟩ := hcon
  have hOut : ∀ c ∈ E, rel i (labC c) = 0 := by
    intro c hc
    by_contra hcin
    obtain ⟨k,l,hkl,hk,hl,hak,hal⟩ := hEL c hc
    rcases interior_two_links_one_internal ⟨i,hi⟩ c k l hcin hkl with ha | ha
    · have := hA (nb c k) ha
      omega
    · have := hA (nb c l) ha
      omega
  set x : ℕ → Bool := fun e => code F (em (81 * i + e)) with hx
  have hd : DegTwo x := by
    intro j hj h0
    rcases em_inc i hi j hj h0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · have := hA ⟨_, h1⟩ (by rw [h2]; exact h0)
      rw [degA_eq_sum, ← code_inN, ← code_inN, ← code_inN] at this
      simp only [hx, h3 0 (by omega), h3 1 (by omega), h3 2 (by omega)]
      exact this
    · have := hC ⟨vm (54 * i + j) - 108, by omega⟩ (by rw [h3]; exact h0)
      rw [degC_eq_sum, ← code_pair, ← code_pair, ← code_pair] at this
      simp only [hx, h4 0 (by omega), h4 1 (by omega), h4 2 (by omega)]
      exact this
  have hcut : ∀ S : ℕ → Prop, ¬ S 0 → (∃ j < 54, S j) →
      ∃ e < 81, x e = true ∧ ¬ (S (eu e) ↔ S (ev e)) := by
    rintro S h0 ⟨j, hj, hS⟩
    by_contra hno
    push Not at hno
    have hj0 : j ≠ 0 := by rintro rfl; exact h0 hS
    -- an edge of the copy does not leave `S`
    have hedge : ∀ g, code F g = true → (∃ e < 81, em (81 * i + e) = g) →
        (S (rel i (labA (nbN g))) ↔ S (rel i (labC (g / 3)))) := by
      rintro g hg ⟨e, he, rfl⟩
      have h1 := hno e he hg
      rcases (em_ends i hi e he).2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3]
      · exact h1
      · exact h1.symm
    have hclosed : ∀ c k, F c k → (S (rel i (labA (nb c k))) ↔ S (rel i (labC c))) := by
      intro c k hck
      have hg : code F (3 * c + k) = true := by rw [code_pair]; simpa using hck
      have h3 : (3 * (c : ℕ) + k) / 3 = c := by omega
      have key : (∃ e < 81, em (81 * i + e) = 3 * c + k) →
          (S (rel i (labA (nb c k))) ↔ S (rel i (labC c))) := by
        intro he
        have := hedge _ hg he
        rwa [h3] at this
      by_cases hc : rel i (labC c) = 0
      · by_cases ha : rel i (labA (nb c k)) = 0
        · rw [hc, ha]
        · apply key
          have hv := vm_labA (nb c k) (nb c k).2 i hi ha
          have hl := rel_lt i (labA (nb c k))
          obtain ⟨t, ht⟩ := (incA_spec (nb c k) c k).1 rfl
          have hin : inN (3 * (nb c k : ℕ) + t) = 3 * c + k := by
            have h1 : inN (3 * (nb c k : ℕ) + t) / 3 = c := congrArg (fun p => (p.1 : ℕ)) ht
            have h2 : inN (3 * (nb c k : ℕ) + t) % 3 = k := congrArg (fun p => (p.2 : ℕ)) ht
            omega
          rcases em_inc i hi _ hl ha with ⟨_, _, h⟩ | ⟨h, _⟩
          · exact ⟨_, inc_lt _ hl t t.2, by rw [h t t.2, hv, hin]⟩
          · have := (nb c k).2
            omega
      · apply key
        have hv := vm_labC c c.2 i hi hc
        have hl := rel_lt i (labC c)
        rcases em_inc i hi _ hl hc with ⟨h, _⟩ | ⟨_, _, _, h⟩
        · omega
        · exact ⟨_, inc_lt _ hl k k.2, by rw [h k k.2, hv]; omega⟩
    let c1 : Fin 108 := if (⟨i,hi⟩ : Fin 4) = 0 then 27 else 0
    let c2 : Fin 108 := if (⟨i,hi⟩ : Fin 4) = 0 then 28 else 1
    have htwo := outside_pair ⟨i,hi⟩
    have h1 : rel i (labC c1) = 0 := by
      by_cases h0 : (⟨i,hi⟩ : Fin 4) = 0 <;> simpa [c1,h0] using htwo.1
    have h2 : rel i (labC c2) = 0 := by
      by_cases h0 : (⟨i,hi⟩ : Fin 4) = 0 <;> simpa [c2,h0] using htwo.2.1
    have hne : c1 ≠ c2 := htwo.2.2
    obtain ⟨c', hc0, hc'E⟩ : ∃ c' : Fin 108, rel i (labC c') = 0 ∧ c' ∉ E := by
      by_cases h : c1 ∈ E
      · refine ⟨c2,h2,?_⟩
        intro h'
        exact hne (card_le_one.1 hE c1 h c2 h')
      · exact ⟨c1,h1,h⟩
    have hall := hF (fun a => S (rel i (labA a))) (fun c => S (rel i (labC c))) hclosed
    have hex : ∃ c : Fin 108, S (rel i (labC c)) := by
      rcases em_inc i hi j hj hj0 with ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩
      · have h4 := hA ⟨_, h1⟩ (by rw [h2]; exact hj0)
        have : 0 < degA nb F ⟨_, h1⟩ := by omega
        obtain ⟨p, hp⟩ := card_pos.1 this
        simp only [mem_filter, mem_univ, true_and] at hp
        refine ⟨p.1, (hclosed _ _ hp.2).1 ?_⟩
        rw [hp.1]
        change S (rel i (labA (vm (54 * i + j))))
        rwa [h2]
      · exact ⟨⟨vm (54 * i + j) - 108, by omega⟩, by rw [h3]; exact hS⟩
    obtain ⟨c, hc⟩ := hex
    have hcE : c ∉ E := by
      intro hm
      exact h0 (hOut c hm ▸ hc)
    have := hall c c' hcE hc'E hc
    rw [hc0] at this
    exact h0 this
  refine no_hamiltonian x hd fun S h1 h2 => ?_
  by_cases h0 : S 0
  · obtain ⟨e, he, hxe, h⟩ := hcut (fun j => ¬ S j) (by simpa using h0) h2
    exact ⟨e, he, hxe, fun h' => h (not_congr h')⟩
  · exact hcut S h0 h1

/-- Let `F` be a set of edges of the skeleton that is connected and meets every vertex of `C`.
Then at least five vertices do not have degree two in `F`. -/
theorem four_exceptions_excluding
    (E : Finset (Fin 108)) (hE : #E ≤ 1)
    (hEL : ∀ c ∈ E, ∃ k l : Fin 3, k ≠ l ∧ F c k ∧ F c l ∧
      degA nb F (nb c k) = 1 ∧ degA nb F (nb c l) = 1)
    (hF : ∀ (TA TC : Fin 108 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', c ∉ E → c' ∉ E → TC c → TC c') :
    4 ≤ #{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} := by
  have h : ∀ i : Fin 4, ∃ v : Fin 108 ⊕ Fin 108,
      v ∈ (univ.filter fun a => degA nb F a ≠ 2).disjSum (univ.filter fun c => degC F c ≠ 2) ∧
      rel i (v.elim (fun a => labA a.1) fun c => labC c.1) ≠ 0 := by
    intro i
    rcases copy_exception_excluding E hE hEL hF i i.2 with ⟨a, h1, h2⟩ | ⟨c, h1, h2⟩
    · exact ⟨.inl a, by simpa using h2, h1⟩
    · exact ⟨.inr c, by simpa using h2, h1⟩
  choose v hv hr using h
  rw [← card_disjSum]
  have := card_le_card_of_injOn (s := (univ : Finset (Fin 4))) v (fun i _ => hv i)
    (fun i _ i' _ h => Fin.ext (rel_unique (hr i) (by rw [h]; exact hr i')))
  simpa using this


end ConnectedEdgePartitions.ModZero
