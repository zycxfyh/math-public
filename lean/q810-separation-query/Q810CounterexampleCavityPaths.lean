import Q810CounterexampleBaseTable

namespace Q810.Counterexample
open Finset SimpleGraph
open scoped BigOperators

theorem mem_nodes_succ (a : Arc) (h : ℕ) (p : List BaseV) :
    p ∈ nodes (h+1) a ↔
      p = [] ∨ ∃ b ∈ children a, ∃ q ∈ nodes h b, p = b.val.1 :: q := by
  simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨b,hb,q,hq,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b,hb,q,hq,rfl⟩
  · rintro (rfl | ⟨b,hb,q,hq,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨b,hb,q,hq,rfl⟩

theorem nil_mem_nodes (a : Arc) (h : ℕ) : [] ∈ nodes h a := by
  cases h <;> simp [nodes]

theorem nodes_length_le {a : Arc} {h : ℕ} {p : List BaseV}
    (hp : p ∈ nodes h a) : p.length ≤ h := by
  induction h generalizing a p with
  | zero =>
    have he : p = [] := Finset.mem_singleton.mp hp
    simp [he]
  | succ h ih =>
    rcases (mem_nodes_succ a h p).mp hp with rfl | ⟨b,_,q,hq,rfl⟩
    · simp
    · simpa using Nat.succ_le_succ (ih hq)

theorem nodes_take {a : Arc} {h : ℕ} {p : List BaseV}
    (hp : p ∈ nodes h a) (k : ℕ) : p.take k ∈ nodes h a := by
  induction h generalizing a p k with
  | zero =>
    have he : p = [] := Finset.mem_singleton.mp hp
    simpa [he] using nil_mem_nodes a 0
  | succ h ih =>
    rcases (mem_nodes_succ a h p).mp hp with rfl | ⟨b,hb,q,hq,rfl⟩
    · simpa using nil_mem_nodes a (h+1)
    · cases k with
      | zero => simpa using nil_mem_nodes a (h+1)
      | succ k =>
        apply (mem_nodes_succ a h _).mpr
        exact Or.inr ⟨b,hb,q.take k,ih hq k,rfl⟩

theorem validPath_nil (a : Arc) : validPath a [] := by
  unfold validPath
  dsimp only
  constructor
  · intro k x y hx hy
    cases k with
    | zero =>
      simp at hx hy
      subst x
      subst y
      exact a.property.symm
    | succ k =>
      cases k <;> simp [Nat.succ_eq_add_one, Nat.add_assoc] at hy
  · intro k x z hx hz
    cases k <;> simp [Nat.succ_eq_add_one, Nat.add_assoc] at hz

theorem validPath_cons_iff (a b : Arc) (hb : b ∈ children a) (p : List BaseV) :
    validPath a (b.val.1 :: p) ↔ validPath b p := by
  have hr : b.val.2 = a.val.1 := (Finset.mem_filter.mp hb).2.1
  have hn : b.val.1 ≠ a.val.2 := (Finset.mem_filter.mp hb).2.2
  unfold validPath
  dsimp only
  rw [hr]
  constructor
  · rintro ⟨hadj,hne⟩
    constructor
    · intro k x y hx hy
      exact hadj (k+1) x y (by simpa using hx) (by simpa [Nat.add_assoc] using hy)
    · intro k x z hx hz
      exact hne (k+1) x z (by simpa using hx) (by simpa [Nat.add_assoc] using hz)
  · rintro ⟨hadj,hne⟩
    constructor
    · intro k x y hx hy
      cases k with
      | zero =>
        simp at hx hy
        subst x
        subst y
        exact a.property.symm
      | succ k =>
        exact hadj k x y (by simpa [Nat.succ_eq_add_one] using hx)
          (by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using hy)
    · intro k x z hx hz
      cases k with
      | zero =>
        simp at hx hz
        subst x
        subst z
        exact hn.symm
      | succ k =>
        exact hne k x z (by simpa [Nat.succ_eq_add_one] using hx)
          (by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using hz)

theorem nodes_valid_iff (h : ℕ) (a : Arc) (p : List BaseV) :
    p ∈ nodes h a ↔ p.length ≤ h ∧ validPath a p := by
  induction h generalizing a p with
  | zero =>
    constructor
    · intro hp
      have he : p = [] := Finset.mem_singleton.mp hp
      subst p
      exact ⟨by simp,validPath_nil a⟩
    · rintro ⟨hl,_⟩
      have he : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
      simp [nodes,he]
  | succ h ih =>
    constructor
    · intro hp
      rcases (mem_nodes_succ a h p).mp hp with rfl | ⟨b,hb,q,hq,rfl⟩
      · exact ⟨by simp,validPath_nil a⟩
      · obtain ⟨hl,hv⟩ := (ih b q).mp hq
        exact ⟨by simpa using Nat.succ_le_succ hl,(validPath_cons_iff a b hb q).mpr hv⟩
    · rintro ⟨hl,hv⟩
      cases p with
      | nil => exact nil_mem_nodes a (h+1)
      | cons z q =>
        have hz : base.Adj a.val.1 z :=
          hv.1 1 a.val.1 z (by rfl) (by rfl)
        have hn : a.val.2 ≠ z :=
          hv.2 0 a.val.2 z (by rfl) (by rfl)
        let b : Arc := ⟨(z,a.val.1),hz.symm⟩
        have hb : b ∈ children a := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,rfl,hn.symm⟩
        have hq : q ∈ nodes h b := (ih b q).mpr
          ⟨by simpa using hl,(validPath_cons_iff a b hb q).mp hv⟩
        exact (mem_nodes_succ a h _).mpr (Or.inr ⟨b,hb,q,hq,rfl⟩)

theorem validPath_take (a : Arc) (p : List BaseV) (hp : validPath a p) (k : ℕ) :
    validPath a (p.take k) := by
  have hm := (nodes_valid_iff p.length a p).mpr ⟨le_rfl,hp⟩
  exact ((nodes_valid_iff p.length a (p.take k)).mp (nodes_take hm k)).2

def prefixSet (p : List BaseV) : Finset (List BaseV) :=
  (Finset.range p.length).image (fun k => p.take (k+1))

theorem prefix_card (p : List BaseV) : (prefixSet p).card = p.length := by
  unfold prefixSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy
  have hxl : x+1 ≤ p.length := Nat.succ_le_of_lt (Finset.mem_range.mp hx)
  have hyl : y+1 ≤ p.length := Nat.succ_le_of_lt (Finset.mem_range.mp hy)
  have he := congrArg List.length hxy
  simp only [List.length_take,Nat.min_eq_left hxl,Nat.min_eq_left hyl] at he
  omega

theorem prefix_subset_nodes {a : Arc} {h : ℕ} {p : List BaseV}
    (hp : p ∈ nodes h a) : prefixSet p ⊆ (nodes h a).erase [] := by
  intro q hq
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
  have hk' : k+1 ≤ p.length := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  apply Finset.mem_erase.mpr
  refine ⟨?_,nodes_take hp _⟩
  intro he
  have he' := congrArg List.length he
  simp [List.length_take,Nat.min_eq_left hk'] at he'

theorem openPath_iff_prefix_subset (S : Finset (List BaseV)) (p : List BaseV) :
    openPath S p ↔ prefixSet p ⊆ S := by
  constructor
  · intro h q hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    exact h (k+1) (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega)) (Nat.zero_lt_succ _)
  · intro h k hk hkpos
    apply h
    apply Finset.mem_image.mpr
    refine ⟨k-1,Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hk
      omega),?_⟩
    congr 1
    omega

end Q810.Counterexample
