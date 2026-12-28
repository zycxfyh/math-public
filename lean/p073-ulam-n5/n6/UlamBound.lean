import UlamCheck
namespace UlamFive
variable {V : Type} [DecidableEq V]

def GoalBound (bound : Nat) (adj : V → V → Bool) (covers : List (List V)) (R P : List V) : Prop :=
  ∀ C : Finset V, Clique adj C → (∀ v ∈ R, v ∈ C) →
    (∀ v ∈ C, v ∈ R ∨ v ∈ P) →
    C.card ≤ bound ∨ ∃ i : Nat, ∀ v ∈ C, v ∈ covers[i]?.getD []

theorem join_bound (bound : Nat) (adj : V → V → Bool) (covers : List (List V))
    (R P : List V) (v : V)
    (iy : GoalBound bound adj covers (R ++ [v]) (P.filter (adj v)))
    (inn : GoalBound bound adj covers R (P.filter fun x => x != v)) :
    GoalBound bound adj covers R P := by
  intro C hc hr hp
  by_cases hvc : v ∈ C
  · apply iy C hc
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
  · apply inn C hc hr
    intro a ha
    rcases hp a ha with ha'|ha'
    · exact Or.inl ha'
    · exact Or.inr (List.mem_filter.mpr ⟨ha',by simp [show a ≠ v from fun e => hvc (e ▸ ha)]⟩)

def ckBound (bound : Nat) (adj : V → V → Bool) (covers : List (List V)) :
    List V → List V → Cert V → Bool
  | R, P, .cyl i => (R ++ P).all (fun x => (covers[i]?.getD []).contains x)
  | R, P, .color G =>
    decide (R.length + G.length ≤ bound) &&
    P.all (fun x => G.any (fun g => g.contains x)) &&
    G.all (fun g => g.all (fun a => g.all (fun b => a == b || !adj a b)))
  | R, P, .branch v y n =>
    P.contains v && ckBound bound adj covers (R ++ [v]) (P.filter (adj v)) y &&
      ckBound bound adj covers R (P.filter (fun x => x != v)) n

theorem ckBound_sound (bound : Nat) (adj : V → V → Bool) (covers : List (List V))
    (R P : List V) (c : Cert V)
    (h : ckBound bound adj covers R P c = true) : GoalBound bound adj covers R P := by
  induction c generalizing R P with
  | cyl i =>
    intro C hc hr hp
    right
    refine ⟨i,?_⟩
    intro x hx
    have hh := List.all_eq_true.mp h x (List.mem_append.mpr (hp x hx))
    simpa using hh
  | color G =>
    simp only [ckBound, Bool.and_eq_true] at h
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
    simp only [ckBound,Bool.and_eq_true] at h
    exact join_bound bound adj covers R P v (iy _ _ h.1.2) (inn _ _ h.2)
end UlamFive

