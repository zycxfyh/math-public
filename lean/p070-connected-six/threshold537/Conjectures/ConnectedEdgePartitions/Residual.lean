import Conjectures.ConnectedEdgePartitions.Exceptional
namespace ConnectedEdgePartitions
open Finset BEdge
section Argument
variable {A C Q : Type} [Fintype A] [Fintype C] [Fintype Q] [DecidableEq A] [DecidableEq C]
  [DecidableEq Q] {nb : C → Fin 3 → A} {M : C → Fin 2 → ℕ} {own : BEdge C M → Q}
  {s n : ℕ} {d : C → ℕ}
namespace Setup
variable (H : Setup nb own s n d)
include H

open scoped Classical in
theorem residual_strict (hnb : ∀ c, Function.Injective (nb c))
    (P : Finset Q) (S : Finset C) (T : Finset A)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S)
    (hγ : ∀ a : A, (∃ p ∈ P, Cross nb own p a) → degA nb (Link nb own) a = 1 → a ∈ T)
    (hT : #T ≤ 1) (hS : 0 < #S) :
    #{e : BEdge C M | own e ∈ P ∧ e.IsPort} < ∑ c ∈ S, d c := by
  classical
  have hlow : 7 * #S ≤ ∑ c ∈ S, d c := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun c _ => H.low c
  have ht := H.port_bound_gamma_local P S hPS T hγ
  by_cases hSc : #S = 1
  · obtain ⟨c,hc⟩ := card_eq_one.1 hSc
    have hA : #{a : A | ∃ p ∈ P, Cross nb own p a} ≤ #T := by
      apply card_le_card
      intro a ha
      obtain ⟨p,hp,hcross⟩ := (mem_filter.mp ha).2
      have hlink : ∀ c' k, nb c' k = a → Link nb own c' k → c' = c := by
        intro c' k hn hl
        have ho := H.cross_unique hcross (hn ▸ hl.1)
        obtain ⟨j,hj⟩ := hl.2
        have hh : own (hub c' k j) ∈ P := by rwa [hj,←ho]
        have hs := hPS (hub c' k j) hh (by simp [IsPort])
        simpa [hc,block] using hs
      have hpos : 0 < degA nb (Link nb own) a := by
        obtain ⟨c',k,hn,hl⟩ := H.exists_link_A hcross
        exact card_pos.2 ⟨(c',k),by simp [hn,hl]⟩
      have hle : degA nb (Link nb own) a ≤ 1 := by
        apply card_le_one.2
        rintro ⟨c1,k1⟩ h1 ⟨c2,k2⟩ h2
        obtain ⟨hn1,hl1⟩ := (mem_filter.mp h1).2
        obtain ⟨hn2,hl2⟩ := (mem_filter.mp h2).2
        have h1c := hlink c1 k1 hn1 hl1
        have h2c := hlink c2 k2 hn2 hl2
        subst c1; subst c2
        have hk := hnb c (hn1.trans hn2.symm)
        exact congrArg (Prod.mk c) hk
      exact hγ a (mem_filter.mp ha).2 (by omega)
    have hb := H.port_bound_cross P S hPS
    omega
  · omega

open scoped Classical in
theorem part_count (P : Finset Q) (S : Finset C)
    (hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S)
    (hSP : ∀ e : BEdge C M, ¬ e.IsPort → e.block ∈ S → own e ∈ P) :
    s * #P = ∑ c ∈ S, size M c + #{e : BEdge C M | own e ∈ P ∧ e.IsPort} := by
  classical
  have h1 : #{e | own e ∈ P} = s * #P := by
    rw [card_eq_sum_card_fiberwise (f := own) (t := P) (fun e he => by simpa using he)]
    rw [sum_congr rfl (g := fun _ => s), sum_const, smul_eq_mul, mul_comm]
    intro p hp
    rw [← H.part p]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hp, h⟩⟩
  rw [← h1, ← card_blocks, ← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro he
      by_cases hn : e.IsPort
      · exact .inr ⟨he,hn⟩
      · exact .inl ⟨hn,hPS e he hn⟩
    · rintro (⟨hn,he⟩ | he)
      · exact hSP e hn he
      · exact he.1
  · rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact h1.1 h2.2

open scoped Classical in
theorem residual_connected (hnb : ∀ c, Function.Injective (nb c))
    (E : Finset C) (R : Finset Q) (T : Finset A)
    (hcover : ∀ e : BEdge C M, ¬ e.IsPort → (own e ∈ R ↔ e.block ∈ E))
    (hbal : (∑ c ∈ E, d c) = #{e : BEdge C M | own e ∈ R ∧ e.IsPort})
    (hT : #T ≤ 1)
    (hγ : ∀ a p, p ∉ R → Cross nb own p a → degA nb (Link nb own) a = 1 → a ∈ T)
    (TA : A → Prop) (TC : C → Prop)
    (h : ∀ c k, Link nb own c k → (TA (nb c k) ↔ TC c))
    (c c' : C) (hcE : c ∉ E) (hc'E : c' ∉ E) (hc : TC c) : TC c' := by
  classical
  by_contra hc'
  let S : Finset C := Eᶜ.filter TC
  let S' : Finset C := Eᶜ.filter fun c => ¬ TC c
  let P : Finset Q := univ.filter fun p => ∃ e : BEdge C M, own e = p ∧ ¬ e.IsPort ∧ e.block ∈ S
  let P' : Finset Q := Rᶜ \ P
  have hPS : ∀ e : BEdge C M, own e ∈ P → ¬ e.IsPort → e.block ∈ S := by
    intro e he hn
    obtain ⟨f,hf,hfn,hfs⟩ := (mem_filter.mp he).2
    have hfc : TC f.block := (mem_filter.mp hfs).2
    have hz := H.uniform (p := own e) (TA := TA) (TC := TC) (fun c k _ => h c k) hf rfl
      ((zone_of_not_port hfn).2 hfc)
    have hnR : own e ∉ R := by
      intro ho
      have hfo : own f ∈ R := hf ▸ ho
      exact (mem_compl.mp (mem_filter.mp hfs).1) ((hcover f hfn).1 hfo)
    exact mem_filter.mpr ⟨mem_compl.mpr (fun he => hnR ((hcover e hn).2 he)),(zone_of_not_port hn).1 hz⟩
  have hSP : ∀ e : BEdge C M, ¬ e.IsPort → e.block ∈ S → own e ∈ P := by
    intro e hn hs
    exact mem_filter.mpr ⟨mem_univ _,e,rfl,hn,hs⟩
  have hPR : P ⊆ Rᶜ := by
    intro p hp
    obtain ⟨e,he,hn,hs⟩ := (mem_filter.mp hp).2
    exact mem_compl.mpr fun hr => (mem_compl.mp (mem_filter.mp hs).1) ((hcover e hn).1 (he ▸ hr))
  have hPS' : ∀ e : BEdge C M, own e ∈ P' → ¬ e.IsPort → e.block ∈ S' := by
    intro e he hn
    obtain ⟨hr,hp⟩ := mem_sdiff.mp he
    have hcE' : e.block ∉ E := fun hh => (mem_compl.mp hr) ((hcover e hn).2 hh)
    exact mem_filter.mpr ⟨mem_compl.mpr hcE',fun ht => hp (hSP e hn (mem_filter.mpr ⟨mem_compl.mpr hcE',ht⟩))⟩
  have hcount := H.part_count P S hPS hSP
  have hSpos : 0 < #S := card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_compl.mpr hcE,hc⟩⟩
  have hS'pos : 0 < #S' := card_pos.mpr ⟨c',mem_filter.mpr ⟨mem_compl.mpr hc'E,hc'⟩⟩
  have ht := H.residual_strict hnb P S T hPS
    (fun a ha h1 => by
      obtain ⟨p,hp,hp'⟩ := ha
      exact hγ a p (mem_compl.mp (hPR hp)) hp' h1) hT hSpos
  have ht' := H.residual_strict hnb P' S' T hPS'
    (fun a ha h1 => by
      obtain ⟨p,hp,hp'⟩ := ha
      exact hγ a p (mem_compl.mp (mem_sdiff.mp hp).1) hp' h1) hT hS'pos
  have hdsum : ∑ c ∈ S, d c + ∑ c ∈ S', d c + ∑ c ∈ E, d c = s + 3*n := by
    have hs := sum_filter_add_sum_filter_not (Eᶜ : Finset C) TC d
    have hh := sum_add_sum_compl E d
    have htot := H.sum_eq
    change (∑ c ∈ S, d c) + (∑ c ∈ S', d c) = ∑ c ∈ Eᶜ, d c at hs
    omega
  have hportsum : #{e : BEdge C M | own e ∈ P ∧ e.IsPort} +
      #{e : BEdge C M | own e ∈ P' ∧ e.IsPort} +
      #{e : BEdge C M | own e ∈ R ∧ e.IsPort} = 3*n := by
    let U : Finset (BEdge C M) := univ.filter fun e => e.IsPort ∧ own e ∉ R
    have hu := card_filter_add_card_filter_not (s := U) (fun e => own e ∈ P)
    have hparts : U.filter (fun e => own e ∈ P) = univ.filter (fun e => own e ∈ P ∧ e.IsPort) := by
      ext e
      simp only [U,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨ha,_⟩,hp⟩;exact ⟨hp,ha⟩
      · rintro ⟨hp,ha⟩;exact ⟨⟨ha,mem_compl.mp (hPR hp)⟩,hp⟩
    have hparts' : U.filter (fun e => own e ∉ P) = univ.filter (fun e => own e ∈ P' ∧ e.IsPort) := by
      ext e
      simp only [U,P',mem_filter,mem_univ,true_and,mem_sdiff,mem_compl]
      tauto
    rw [hparts,hparts'] at hu
    have hv := card_filter_add_card_filter_not
      (s := univ.filter (fun e : BEdge C M => e.IsPort)) (fun e => own e ∈ R)
    rw [card_ports,H.cardC] at hv
    simp only [filter_filter,and_comm] at hv
    change #{e : BEdge C M | own e ∈ P ∧ e.IsPort} +
      #{e : BEdge C M | own e ∈ P' ∧ e.IsPort} = #U at hu
    have hv' : #{e : BEdge C M | own e ∈ R ∧ e.IsPort} + #U = 3*n := by
      simpa only [U, and_comm] using hv
    omega
  have hsz : ∑ c ∈ S, d c + ∑ c ∈ S, size M c = 2 * s * #S := by
    rw [← sum_add_distrib,sum_congr rfl fun c _ => H.size_eq c,sum_const,smul_eq_mul,mul_comm]
  generalize #{e : BEdge C M | own e ∈ P ∧ e.IsPort} = t at hcount ht hportsum
  generalize #{e : BEdge C M | own e ∈ P' ∧ e.IsPort} = t' at ht' hportsum
  have h1 : s * #P < s * (2 * #S) := by linarith [mul_assoc 2 s #S,mul_left_comm 2 s #S]
  have h2 : s * (2 * #S) < s * (#P + 1) := by
    linarith [mul_assoc 2 s #S,mul_left_comm 2 s #S,mul_add s #P 1]
  have h3 := lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
  have h4 := lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
  omega
end Setup
end Argument
end ConnectedEdgePartitions
