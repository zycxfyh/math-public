import Conjectures.ConnectedEdgePartitions.Blocks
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
theorem exceptional_pair (a b : A)
    (ha : degA nb (Link nb own) a = 1) (hb : degA nb (Link nb own) b = 1) (hab : a ≠ b) :
    ∃ (c : C) (p q : Q), p ≠ q ∧
      (∀ f, own f = p → ¬ f.IsPort → f.block = c) ∧
      (∀ f, own f = q → ¬ f.IsPort → f.block = c) ∧
      (∀ u, Cross nb own p u ∨ Cross nb own q u ↔ u = a ∨ u = b) ∧
      (∀ u, degA nb (Link nb own) u = 1 → u = a ∨ u = b) ∧
      (∀ c' k, nb c' k = a → Link nb own c' k → c' = c) ∧
      (∀ c' k, nb c' k = b → Link nb own c' k → c' = c) := by
  -- the parts inside a block and their blocks
  set I : Finset Q := univ.filter fun p => ∀ a, ¬ Cross nb own p a with hI
  choose e he using fun p => (H.exists_not_port p)
  have hblock : ∀ p ∈ I, ∀ f, own f = p → ¬ f.IsPort → f.block = (e p).block := fun p hp f hf _ =>
    H.inside_block (mem_filter.1 hp).2 (he p).1 hf
  set J : Finset C := univ.filter fun c => c ∉ I.image fun p => (e p).block with hJ
  have hIJ : #I + #J = n := by
    have h1 : #(I.image fun p => (e p).block) = #I := by
      refine card_image_of_injOn fun p hp q hq h => ?_
      apply H.block_unique (hblock p hp) (fun f hf hf' => (hblock q hq f hf hf').trans h.symm)
      have hp0 : #{a | Cross nb own p a} = 0 := card_eq_zero.2
        (filter_eq_empty_iff.2 fun a _ => (mem_filter.1 hp).2 a)
      have hq0 : #{a | Cross nb own q a} = 0 := card_eq_zero.2
        (filter_eq_empty_iff.2 fun a _ => (mem_filter.1 hq).2 a)
      omega
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset C))
      fun c => c ∈ I.image fun p => (e p).block
    rw [filter_mem_eq_inter, univ_inter, h1, card_univ, H.cardC] at h2
    exact h2
  -- the vertices of `A` at which no part has two edges
  set U : Finset A := univ.filter fun a => ∀ p, ¬ Cross nb own p a with hU
  let N : Q → ℕ := fun p => #{a | Cross nb own p a}
  have hN : ∑ p ∈ Iᶜ, N p + #U = n := by
    have h1 : ∑ p ∈ Iᶜ, N p = ∑ p, N p := by
      refine sum_subset (subset_univ _) fun p _ hp => ?_
      have hp : p ∈ I := by simpa using hp
      exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ => (mem_filter.1 hp).2 a)
    have h2 : ∑ p, N p = ∑ a, #{p | Cross nb own p a} := by
      simp only [N, card_filter]
      exact sum_comm
    have h3 : ∀ a, #{p | Cross nb own p a} + (if a ∈ U then 1 else 0) = 1 := by
      intro a
      by_cases ha : a ∈ U
      · rw [ite_eq_left ha, card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ => (mem_filter.1 ha).2 p)]
      · have : ∃ p, Cross nb own p a := by simpa [hU] using ha
        obtain ⟨p, hp⟩ := this
        rw [ite_eq_right ha, add_zero, card_eq_one]
        refine ⟨p, ?_⟩
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hq => H.cross_unique hq hp, fun h => h ▸ hp⟩
    have h4 := sum_congr rfl fun a (_ : a ∈ (univ : Finset A)) => h3 a
    rw [sum_add_distrib, sum_const, card_univ, H.cardA, smul_eq_mul, mul_one, ← card_filter,
      filter_mem_eq_inter, univ_inter] at h4
    rw [h1, h2, h4]
  have hNpos : ∀ p ∈ Iᶜ, 1 ≤ N p := by
    intro p hp
    have : ∃ a, Cross nb own p a := by simpa [hI] using hp
    obtain ⟨a, ha⟩ := this
    exact card_pos.2 ⟨a, by simpa using ha⟩
  -- the balance of formula (3)
  have hbal : ∑ p ∈ Iᶜ, (N p - 1) + #U + #J = 1 := by
    have h1 : ∑ p ∈ Iᶜ, (N p - 1) + #Iᶜ = ∑ p ∈ Iᶜ, N p := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun p hp => Nat.sub_add_cancel (hNpos p hp)
    have h2 := card_add_card_compl I
    have := H.cardQ
    omega
  have hmem : ∀ {p a}, Cross nb own p a → p ∈ Iᶜ := by
    intro p a h
    simp only [hI, mem_compl, mem_filter, mem_univ, true_and, not_forall, not_not]
    exact ⟨a, h⟩
  -- vertices of `A` of degree one
  have hdegA1 : ∀ a, degA nb (Link nb own) a = 1 → ∃ p c, Cross nb own p a ∧
      ∀ c' k, nb c' k = a → Link nb own c' k → c' = c := by
    intro a ha
    obtain ⟨⟨c, k⟩, hck⟩ := card_eq_one.1 ha
    have h1 : (c, k) ∈ univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a ∧ Link nb own p.1 p.2 := by
      rw [hck]; exact mem_singleton_self _
    obtain ⟨h1, h2⟩ := (mem_filter.1 h1).2
    refine ⟨_, c, h1 ▸ h2.1, fun c' k' h3 h4 => ?_⟩
    have : (c', k') ∈ univ.filter fun p : C × Fin 3 =>
        nb p.1 p.2 = a ∧ Link nb own p.1 p.2 := mem_filter.2 ⟨mem_univ _, h3, h4⟩
    rw [hck, mem_singleton] at this
    exact (Prod.mk.inj this).1
  -- a crossing part in a single block `c` shows that `c` is in `J`
  have hinJ : ∀ {p a c}, N p = 1 → Cross nb own p a → (∀ f, own f = p → ¬ f.IsPort → f.block = c) →
      c ∈ J := by
    intro p a c hNp hp hc
    simp only [hJ, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
    rintro q hq rfl
    have hp1 : 1 ≤ N p := hNpos p (hmem hp)
    have hp2 : N p - 1 ≤ ∑ u ∈ Iᶜ, (N u - 1) :=
      single_le_sum (f := fun u => N u - 1) (fun _ _ => Nat.zero_le _) (hmem hp)
    have hq0 : #{b | Cross nb own q b} = 0 := card_eq_zero.2
      (filter_eq_empty_iff.2 fun b _ => (mem_filter.1 hq).2 b)
    have hbound : #{b | Cross nb own p b} + #{b | Cross nb own q b} ≤ 1 := by
      change N p + #{b | Cross nb own q b} ≤ 1
      omega
    have := H.block_unique hc (hblock q hq) hbound
    subst this
    exact (mem_filter.1 hq).2 a hp
  have hone : ∀ {p a}, Cross nb own p a → N p = 1 → ∀ a', Cross nb own p a' → a' = a := by
    intro p a ha h1 a' ha'
    exact card_le_one.1 h1.le a' (by simpa using ha') a (by simpa using ha)
  have hle : ∀ p ∈ Iᶜ, N p - 1 ≤ ∑ p ∈ Iᶜ, (N p - 1) := fun p hp =>
    single_le_sum (f := fun p => N p - 1) (fun _ _ => Nat.zero_le _) hp
  set γ := #{a | degA nb (Link nb own) a = 1} with hγ
  have hγU : #U = 1 → γ = 0 := by
    intro hU1
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun a _ ha => ?_)
    obtain ⟨p, c, hp, hc⟩ := hdegA1 a ha
    have h1 := hle p (hmem hp)
    have h2 := hNpos p (hmem hp)
    have := card_pos.2 ⟨c, hinJ (by omega) hp (H.single hp (hone hp (by omega)) hc)⟩
    omega
  obtain ⟨p,c,hp,hc⟩ := hdegA1 a ha
  obtain ⟨q,c',hq,hc'⟩ := hdegA1 b hb
  have np := hNpos p (hmem hp)
  have nq := hNpos q (hmem hq)
  have lp := hle p (hmem hp)
  have lq := hle q (hmem hq)
  by_cases hNp : N p = 1
  · have sp := H.single hp (hone hp hNp) hc
    have jc := hinJ hNp hp sp
    have jpos : 1 ≤ #J := card_pos.2 ⟨c,jc⟩
    have hNq : N q = 1 := by omega
    have sq := H.single hq (hone hq hNq) hc'
    have jc' := hinJ hNq hq sq
    have hcc : c = c' := card_le_one.1 (by omega) c jc c' jc'
    subst c'
    have hpq : p ≠ q := by
      rintro rfl
      exact hab (hone hp hNp b hq).symm
    have hbound : #{u | Cross nb own p u} + #{u | Cross nb own q u} ≤ 2 := by
      change N p + N q ≤ 2
      omega
    obtain ⟨hd,ht,hcover⟩ := H.block_pair_saturation sp sq hbound hpq
    refine ⟨c,p,q,hpq,sp,sq,?_,?_,hc,hc'⟩
    · intro u
      constructor
      · rintro (hu | hu)
        · exact .inl (hone hp hNp u hu)
        · exact .inr (hone hq hNq u hu)
      · rintro (rfl | rfl)
        · exact .inl hp
        · exact .inr hq
    · intro u hu
      obtain ⟨r,cr,hr,hcr⟩ := hdegA1 u hu
      have nr := hNpos r (hmem hr)
      have lr := hle r (hmem hr)
      have hNr : N r = 1 := by omega
      have sr := H.single hr (hone hr hNr) hcr
      have jr := hinJ hNr hr sr
      have hcr' : cr = c := card_le_one.1 (by omega) cr jr c jc
      subst cr
      obtain ⟨f,hf,hf'⟩ := H.exists_not_port r
      have howner := hcover f hf' (sr f hf hf')
      rw [hf] at howner
      simp only [mem_insert,mem_singleton] at howner
      rcases howner with rfl | rfl
      · exact .inl (hone hp hNp u hr)
      · exact .inr (hone hq hNq u hr)
  · have hNp2 : N p = 2 := by omega
    have jzero : #J = 0 := by omega
    have hNq : N q ≠ 1 := by
      intro hn
      have := card_pos.2 ⟨c',hinJ hn hq (H.single hq (hone hq hn) hc')⟩
      omega
    have hpq : p = q := by
      by_contra hne
      have hh := sum_le_sum_of_subset (f := fun r => N r - 1)
        (s := {p,q}) (t := Iᶜ) (by
          intro r hr
          simp only [mem_insert,mem_singleton] at hr
          rcases hr with rfl | rfl
          exacts [hmem hp,hmem hq])
      rw [sum_pair hne] at hh
      omega
    subst q
    have hset : ({a,b} : Finset A) = univ.filter fun u => Cross nb own p u := by
      refine eq_of_subset_of_card_le ?_ (by rw [card_pair hab]; exact hNp2.le)
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl <;> simpa
    have hall : ∀ u, Cross nb own p u → u = a ∨ u = b := by
      intro u hu
      have : u ∈ ({a,b} : Finset A) := by rw [hset]; simpa using hu
      simpa using this
    have sp := H.double hab hp hq hall hc hc'
    obtain ⟨f,hf,hfn⟩ := H.exists_not_port p
    have hcc : c' = c := by
      have ss := H.double hab.symm hq hp (fun u hu => (hall u hu).symm) hc' hc
      exact (ss f hf hfn).symm.trans (sp f hf hfn)
    subst c'
    have hnotJ : c ∉ J := by
      intro h
      have := card_pos.2 ⟨c,h⟩
      omega
    have himage : c ∈ I.image (fun r => (e r).block) := by simpa [hJ] using hnotJ
    obtain ⟨q0,hqI,hqc⟩ := mem_image.mp himage
    have sq : ∀ f, own f = q0 → ¬ f.IsPort → f.block = c :=
      fun f hf hn => (hblock q0 hqI f hf hn).trans hqc
    have hqp : q0 ≠ p := by
      rintro rfl
      exact (mem_filter.1 hqI).2 a hp
    refine ⟨c,p,q0,hqp.symm,sp,sq,?_,?_,hc,hc'⟩
    · intro u
      constructor
      · rintro (hu | hu)
        · exact hall u hu
        · exact False.elim ((mem_filter.1 hqI).2 u hu)
      · rintro (rfl | rfl)
        · exact .inl hp
        · exact .inl hq
    · intro u hu
      obtain ⟨r,cr,hr,hcr⟩ := hdegA1 u hu
      have nr := hNpos r (hmem hr)
      have lr := hle r (hmem hr)
      by_cases hn : N r = 1
      · have := card_pos.2 ⟨cr,hinJ hn hr (H.single hr (hone hr hn) hcr)⟩
        omega
      · have hrp : r = p := by
          by_contra hne
          have hh := sum_le_sum_of_subset (f := fun r => N r - 1)
            (s := {r,p}) (t := Iᶜ) (by
              intro x hx
              simp only [mem_insert,mem_singleton] at hx
              rcases hx with rfl | rfl
              exacts [hmem hr,hmem hp])
          rw [sum_pair hne] at hh
          omega
        exact hall u (hrp ▸ hr)

end Setup
end Argument
end ConnectedEdgePartitions
