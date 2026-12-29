import Conjectures.ConnectedEdgePartitions.Residual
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
theorem near_cycle_low8 (hnb : ∀ c, Function.Injective (nb c)) (hn : 3 ≤ n)
    (h8 : ∀ c, 8 ≤ d c) :
    (∀ (TA : A → Prop) (TC : C → Prop),
      (∀ c k, Link nb own c k → (TA (nb c k) ↔ TC c)) → ∀ c c', TC c → TC c') ∧
    ((#{a | degA nb (Link nb own) a ≠ 2} + #{c | degC (Link nb own) c ≠ 2} ≤ 2) ∨
     ((#{a | degA nb (Link nb own) a ≠ 2} + #{c | degC (Link nb own) c ≠ 2} ≤ 3) ∧
      ∃ a, degA nb (Link nb own) a = 0) ∨
     ((#{a | degA nb (Link nb own) a ≠ 2} + #{c | degC (Link nb own) c ≠ 2} ≤ 4) ∧
      ∃ c k, Link nb own c k ∧ degC (Link nb own) c = 3 ∧ degA nb (Link nb own) (nb c k) = 1)) := by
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
  have hg : γ ≤ 1 := by
    by_contra hg
    obtain ⟨a,ha,b,hb,hab⟩ : ∃ a : A, degA nb (Link nb own) a = 1 ∧
        ∃ b : A, degA nb (Link nb own) b = 1 ∧ a ≠ b := by
      by_contra hno
      apply hg
      apply card_le_one.2
      intro a ha b hb
      by_contra hne
      exact hno ⟨a,(mem_filter.mp ha).2,b,(mem_filter.mp hb).2,hne⟩
    obtain ⟨c,p,q,hpq,hp,hq,hall,hγall,hca,hcb⟩ := H.exceptional_pair a b ha hb hab
    have hdisj : Disjoint (univ.filter fun u => Cross nb own p u) (univ.filter fun u => Cross nb own q u) := by
      rw [disjoint_left]
      intro u hu hv
      exact hpq (H.cross_unique (mem_filter.mp hu).2 (mem_filter.mp hv).2)
    have heq : (univ.filter fun u => Cross nb own p u) ∪ (univ.filter fun u => Cross nb own q u) = ({a,b} : Finset A) := by
      ext u
      simp only [mem_union,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      exact hall u
    have hcross := congrArg card heq
    rw [card_union_of_disjoint hdisj,card_pair hab] at hcross
    have hbound : #{u | Cross nb own p u} + #{u | Cross nb own q u} ≤ 2 := hcross.le
    obtain ⟨hd,ht,hfill⟩ := H.block_pair_saturation hp hq hbound hpq
    have := h8 c
    omega
  have hconn : ∀ (TA : A → Prop) (TC : C → Prop),
      (∀ c k, Link nb own c k → (TA (nb c k) ↔ TC c)) → ∀ c c', TC c → TC c' := by
    intro TA TC hh c c' hc
    exact H.residual_connected hnb (∅ : Finset C) (∅ : Finset Q)
      (univ.filter fun a => degA nb (Link nb own) a = 1)
      (by simp) (by simp) hg (by intro a p hp hcross ha; exact mem_filter.mpr ⟨mem_univ _,ha⟩)
      TA TC hh c c' (by simp) (by simp) hc
  have hlinkC : ∀ c : C, ∃ k, Link nb own c k := by
    intro c
    by_contra hno
    push Not at hno
    have hlt : #({c} : Finset C) < #(univ : Finset C) := by
      rw [card_univ,H.cardC,card_singleton]
      omega
    obtain ⟨c',_,hc'⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hcc : c' ≠ c := by simpa using hc'
    refine hcc (hconn (fun _ => False) (· = c) ?_ c c' rfl)
    intro c'' k hl
    simp only [false_iff]
    rintro rfl
    exact hno k hl
  refine ⟨hconn,?_⟩
  -- the degrees
  have hA3 : ∀ a, degA nb (Link nb own) a ≤ 3 := by
    intro a
    refine le_trans (card_le_card fun p hp => ?_) (H.cubic a).le
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hp.1
  have hA0 : ∀ a, degA nb (Link nb own) a = 0 → a ∈ U := by
    intro a ha
    by_contra hU'
    have : ∃ p, Cross nb own p a := by simpa [hU] using hU'
    obtain ⟨p, hp⟩ := this
    obtain ⟨c, k, h1, h2⟩ := H.exists_link_A hp
    have : (c, k) ∈ univ.filter fun p : C × Fin 3 => nb p.1 p.2 = a ∧ Link nb own p.1 p.2 :=
      mem_filter.2 ⟨mem_univ _, h1, h2⟩
    rw [card_eq_zero.1 ha] at this
    exact notMem_empty _ this
  have hC0 : ∀ c, 1 ≤ degC (Link nb own) c := by
    intro c
    obtain ⟨k, hk⟩ := hlinkC c
    exact card_pos.2 ⟨k, by simpa using hk⟩
  have hC3 : ∀ c, degC (Link nb own) c ≤ 3 := fun c => (card_le_univ _).trans (by simp)
  have hCJ0 : ∀ c, degC (Link nb own) c = 3 → c ∈ J := by
    intro c hc
    simp only [hJ, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
    rintro p hp rfl
    obtain ⟨k, hk⟩ := H.inside_degree (mem_filter.1 hp).2 (he p).1
    have : univ.filter (fun k => Link nb own (e p).block k) ⊆ univ.erase k := by
      intro k' hk'
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl
      exact hk (mem_filter.1 hk').2
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    unfold degC at hc
    omega
  -- double counting of the links
  have hdc : ∑ a, degA nb (Link nb own) a = ∑ c, degC (Link nb own) c := by
    have h1 : ∑ c, degC (Link nb own) c =
        #{p : C × Fin 3 | Link nb own p.1 p.2} := by
      simp only [degC, card_filter, Fintype.sum_prod_type]
    rw [h1, card_eq_sum_card_fiberwise (f := fun p : C × Fin 3 => nb p.1 p.2) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun a _ => ?_
    rw [degA, filter_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  have hbadA : #{a | degA nb (Link nb own) a ≠ 2} + 2 * n ≤
      ∑ a, degA nb (Link nb own) a + 3 * #U + 2 * γ := by
    have h1 : ∀ a, (if degA nb (Link nb own) a ≠ 2 then 1 else 0) + 2 ≤
        degA nb (Link nb own) a + 3 * (if a ∈ U then 1 else 0) +
          2 * (if degA nb (Link nb own) a = 1 then 1 else 0) := by
      intro a
      have h1 := hA3 a
      have h2 := hA0 a
      by_cases h3 : a ∈ U
      · simp only [h3, ite_true]; split_ifs <;> omega
      · have : degA nb (Link nb own) a ≠ 0 := fun h => h3 (h2 h)
        simp only [h3, ite_false]; split_ifs <;> omega
    have h2 := sum_le_sum fun a (_ : a ∈ (univ : Finset A)) => h1 a
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ, H.cardA,
      smul_eq_mul] at h2
    rw [filter_mem_eq_inter, univ_inter] at h2
    omega
  have hbadC : #{c | degC (Link nb own) c ≠ 2} + ∑ c, degC (Link nb own) c ≤
      2 * n + 2 * #J := by
    have h1 : ∀ c, (if degC (Link nb own) c ≠ 2 then 1 else 0) + degC (Link nb own) c ≤
        2 + 2 * (if c ∈ J then 1 else 0) := by
      intro c
      have h1 := hC3 c
      have h2 := hC0 c
      by_cases h3 : c ∈ J
      · simp only [h3, ite_true]; split_ifs <;> omega
      · have : degC (Link nb own) c ≠ 3 := fun h => h3 (hCJ0 c h)
        simp only [h3, ite_false]; split_ifs <;> omega
    have h2 := sum_le_sum fun c (_ : c ∈ (univ : Finset C)) => h1 c
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, card_univ, H.cardC,
      smul_eq_mul] at h2
    rw [filter_mem_eq_inter, univ_inter] at h2
    omega
  have hUle : #U ≤ 1 := by omega
  by_cases hUzero : #U = 0
  · by_cases hγzero : γ = 0
    · left
      omega
    · have hγone : γ = 1 := by omega
      by_cases hJzero : #J = 0
      · left
        omega
      · have hJone : #J = 1 := by omega
        by_cases hCthree : ∃ c, degC (Link nb own) c = 3
        · right
          right
          refine ⟨by omega,?_⟩
          obtain ⟨c,hc⟩ := hCthree
          have jc := hCJ0 c hc
          have haPos : 0 < #{a | degA nb (Link nb own) a = 1} := by
            rw [← hγ]; omega
          obtain ⟨a,ha⟩ := card_pos.1 haPos
          have ha1 := (mem_filter.mp ha).2
          obtain ⟨p,c',hp,hc'⟩ := hdegA1 a ha1
          have np := hNpos p (hmem hp)
          have lp := hle p (hmem hp)
          have hNp : N p = 1 := by omega
          have sp := H.single hp (hone hp hNp) hc'
          have jc' := hinJ hNp hp sp
          have hJle : #J ≤ 1 := by omega
          have hcc : c' = c := card_le_one.1 hJle c' jc' c jc
          subst c'
          obtain ⟨c'',k,hn,hl⟩ := H.exists_link_A hp
          have hcc := hc' c'' k hn hl
          subst c''
          exact ⟨c,k,hl,hc,by rwa [hn]⟩
        · left
          have hpoint : ∀ c, (if degC (Link nb own) c ≠ 2 then 1 else 0) +
              degC (Link nb own) c ≤ 2 := by
            intro c
            have h1 := hC0 c
            have h2 := hC3 c
            have h3 : degC (Link nb own) c ≠ 3 := fun hh => hCthree ⟨c,hh⟩
            split_ifs <;> omega
          have htot := sum_le_sum fun c (_ : c ∈ (univ : Finset C)) => hpoint c
          simp only [sum_add_distrib,←card_filter,sum_const,card_univ,H.cardC,smul_eq_mul] at htot
          omega
  · have hUone : #U = 1 := by omega
    have hγzero := hγU hUone
    by_cases hAzero : ∃ a, degA nb (Link nb own) a = 0
    · exact .inr (.inl ⟨by omega,hAzero⟩)
    · left
      have hApoint : ∀ a, (if degA nb (Link nb own) a ≠ 2 then 1 else 0) + 2 ≤
          degA nb (Link nb own) a := by
        intro a
        have hzero : degA nb (Link nb own) a ≠ 0 := fun h => hAzero ⟨a,h⟩
        have hone : degA nb (Link nb own) a ≠ 1 := by
          intro ha
          have hmem : a ∈ univ.filter (fun a => degA nb (Link nb own) a = 1) := by simp [ha]
          have hpos := card_pos.2 ⟨a,hmem⟩
          rw [←hγ] at hpos
          omega
        have hmax := hA3 a
        split_ifs <;> omega
      have htot := sum_le_sum fun a (_ : a ∈ (univ : Finset A)) => hApoint a
      simp only [sum_add_distrib,←card_filter,sum_const,card_univ,H.cardA,smul_eq_mul] at htot
      omega

end Setup
end Argument
end ConnectedEdgePartitions
