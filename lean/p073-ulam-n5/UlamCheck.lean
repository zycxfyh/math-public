import UlamCore
namespace UlamFive
variable {V : Type} [DecidableEq V]
inductive Cert (V : Type) where
  | cyl (i : Nat)
  | color (groups : List (List V))
  | branch (v : V) (yes no : Cert V)
deriving Inhabited

def ck (adj : V → V → Bool) (cyls : List (List V)) :
    List V → List V → Cert V → Bool
  | R, P, .cyl i => (R ++ P).all (fun x => (cyls[i]?.getD []).contains x)
  | R, P, .color G =>
    decide (R.length + G.length ≤ 18) &&
    P.all (fun x => G.any (fun g => g.contains x)) &&
    G.all (fun g => g.all (fun a => g.all (fun b => a == b || !adj a b)))
  | R, P, .branch v y n =>
    P.contains v && ck adj cyls (R ++ [v]) (P.filter (adj v)) y &&
      ck adj cyls R (P.filter (fun x => x != v)) n

def Goal (adj : V → V → Bool) (cyls : List (List V)) (R P : List V) : Prop :=
  ∀ C : Finset V, Clique adj C → (∀ v ∈ R, v ∈ C) →
    (∀ v ∈ C, v ∈ R ∨ v ∈ P) →
    C.card ≤ 18 ∨ ∃ i : Nat, ∀ v ∈ C, v ∈ cyls[i]?.getD []

theorem ck_sound (adj : V → V → Bool) (cyls : List (List V))
    (hdiag : ∀ v, adj v v = false) (R P : List V) (c : Cert V)
    (h : ck adj cyls R P c = true) : Goal adj cyls R P := by
  induction c generalizing R P with
  | cyl i =>
    intro C hc hr hp
    right
    refine ⟨i,?_⟩
    intro x hx
    have hh := List.all_eq_true.mp h x (List.mem_append.mpr (hp x hx))
    simpa using hh
  | color G =>
    simp only [ck, Bool.and_eq_true] at h
    obtain ⟨⟨hbound,hcover⟩,hind⟩ := h
    intro C hc hr hp
    left
    let A := C ∩ R.toFinset
    let B := C \ R.toFinset
    have hA : A.card ≤ R.length :=
      (Finset.card_le_card Finset.inter_subset_right).trans (List.toFinset_card_le R)
    have hB : B.card ≤ G.length := by
      apply group_bound adj B
      · intro a ha b hb hab
        exact hc a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1 hab
      · intro g hg a ha b hb hab
        have h1 := List.all_eq_true.mp hind g hg
        have h2 := List.all_eq_true.mp h1 a ha
        have h3 := List.all_eq_true.mp h2 b hb
        simpa [hab] using h3
      · intro a ha
        have hap : a ∈ P := (hp a (Finset.mem_sdiff.mp ha).1).resolve_left
          (fun hh => (Finset.mem_sdiff.mp ha).2 (by simpa using hh))
        have h1 := List.all_eq_true.mp hcover a hap
        obtain ⟨g,hg,hag⟩ := List.any_eq_true.mp h1
        exact ⟨g,hg,by simpa using hag⟩
    have hsum : A.card + B.card = C.card := by
      dsimp [A,B]
      rw [Nat.add_comm]
      exact Finset.card_sdiff_add_card_inter C R.toFinset
    simp only [decide_eq_true_eq] at hbound
    omega
  | branch v y n iy inn =>
    simp only [ck, Bool.and_eq_true] at h
    obtain ⟨⟨hv,hy⟩,hn⟩ := h
    intro C hc hr hp
    by_cases hvc : v ∈ C
    · apply iy (R ++ [v]) (P.filter (adj v)) hy C hc
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact hr a ha
        · simp at ha
          simpa [ha] using hvc
      · intro a ha
        rcases hp a ha with ha'|ha'
        · exact Or.inl (List.mem_append_left _ ha')
        · by_cases he : a = v
          · exact Or.inl (by simp [he])
          · exact Or.inr (List.mem_filter.mpr ⟨ha',hc v hvc a ha (Ne.symm he)⟩)
    · apply inn R (P.filter (fun x => x != v)) hn C hc hr
      intro a ha
      rcases hp a ha with ha'|ha'
      · exact Or.inl ha'
      · exact Or.inr (List.mem_filter.mpr ⟨ha',by simp [show a ≠ v from fun e => hvc (e ▸ ha)]⟩)
end UlamFive



