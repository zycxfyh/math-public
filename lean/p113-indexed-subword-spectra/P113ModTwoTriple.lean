import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Perm.Basic

/-! Candidate only: ternary Maltsev invariance under the actual mod-two
indexed decks, independent of B_h and all native P113 proof objects. -/
namespace P113ModTwoTriple

variable {A : Type*} [DecidableEq A]

abbrev dc (w p : List A) : ℕ := (w.sublistsLen p.length).count p

theorem single_count (a b c x : A) :
    dc [a,b,c] [x]=[a,b,c].count x := by
  simp [dc,List.sublistsLen_succ_cons,List.count_cons,Nat.add_comm,
    Nat.add_left_comm,Nat.add_assoc]

theorem double_count (a b c x : A) :
    dc [a,b,c] [x,x] =
      if [a,b,c].count x=3 then 3 else
        if [a,b,c].count x=2 then 1 else 0 := by
  by_cases ha:a=x <;> by_cases hb:b=x <;> by_cases hc:c=x <;>
    simp [dc,List.sublistsLen_succ_cons,List.count_cons,ha,hb,hc,eq_comm]

theorem count_three_le (a b c x:A) : [a,b,c].count x≤3 := by
  by_cases ha:a=x <;> by_cases hb:b=x <;> by_cases hc:c=x <;>
    simp [List.count_cons,ha,hb,hc,eq_comm]

/-- Exact multiplicity from one-letter and equal-letter pair parity. -/
theorem count_pair_parity_injective {j k : ℕ} (hj:j≤3) (hk:k≤3)
    (h₁:j%2=k%2)
    (h₂:(if j=3 then 3 else if j=2 then 1 else 0)%2 =
        (if k=3 then 3 else if k=2 then 1 else 0)%2) : j=k := by
  split_ifs at h₂ <;> omega

theorem triple_perm (a b c d e f:A)
    (h:∀ p:List A,p.length≤2→dc [a,b,c] p%2=dc [d,e,f] p%2) :
    [a,b,c].Perm [d,e,f] := by
  apply List.perm_iff_count.mpr
  intro x
  have h₁:=h [x] (by simp)
  have h₂:=h [x,x] (by simp)
  simp only [single_count] at h₁
  simp only [double_count] at h₂
  exact count_pair_parity_injective (count_three_le a b c x)
    (count_three_le d e f x) h₁ h₂

theorem perm_pair_cases {a b d e:A} (h:[a,b].Perm [d,e]) :
    (d=a ∧ e=b) ∨ (d=b ∧ e=a) := by
  have hm:d∈[a,b] := h.symm.subset (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with hd|hd
  · subst d
    have he:e∈[b] := h.cons_inv.symm.subset (by simp)
    exact Or.inl ⟨rfl,by simpa using he⟩
  · subst d
    have hh:[b,a].Perm [b,e] := (List.Perm.swap a b []).trans h
    have he:e∈[a] := hh.cons_inv.symm.subset (by simp)
    exact Or.inr ⟨rfl,by simpa using he⟩

theorem perm_triple_cases {a b c d e f:A} (h:[a,b,c].Perm [d,e,f]) :
    (d=a ∧ e=b ∧ f=c) ∨ (d=a ∧ e=c ∧ f=b) ∨
    (d=b ∧ e=a ∧ f=c) ∨ (d=b ∧ e=c ∧ f=a) ∨
    (d=c ∧ e=a ∧ f=b) ∨ (d=c ∧ e=b ∧ f=a) := by
  have hm:d∈[a,b,c] := h.symm.subset (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with hd|hd|hd
  · subst d
    rcases perm_pair_cases h.cons_inv with hh|hh
    · exact Or.inl ⟨rfl,hh⟩
    · exact Or.inr (Or.inl ⟨rfl,hh⟩)
  · subst d
    have hh:[b,a,c].Perm [b,e,f] := (List.Perm.swap a b [c]).trans h
    rcases perm_pair_cases hh.cons_inv with hp|hp
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,hp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hp⟩)))
  · subst d
    have hs:[c,a,b].Perm [a,b,c] :=
      (List.Perm.swap a c [b]).trans ((List.Perm.swap b c []).cons a)
    rcases perm_pair_cases (hs.trans h).cons_inv with hh|hh
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hh⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hh⟩))))

/-- Mod-two triple deck invariance of every genuine Maltsev operation.
Only the actual neighboring-repeat classes collide; no algebra-specific
enumeration or assumed term-coefficient relation is used. -/
theorem maltsev_triple_mod_two (m:A→A→A→A)
    (hL:∀ a b,m a a b=b) (hR:∀ a b,m a b b=a)
    (a b c d e f:A)
    (h:∀ p:List A,p.length≤2→dc [a,b,c] p%2=dc [d,e,f] p%2) :
    m a b c=m d e f := by
  have hp := triple_perm a b c d e f h
  have hab:=h [a,b] (by simp)
  have hac:=h [a,c] (by simp)
  have hbc:=h [b,c] (by simp)
  clear h
  rcases perm_triple_cases hp with ⟨hd,he,hf⟩|⟨hd,he,hf⟩|
    ⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩
  all_goals subst d; subst e; subst f
  all_goals
    by_cases h₁:a=b <;> by_cases h₂:a=c <;> by_cases h₃:b=c <;>
      simp_all [dc,List.sublistsLen_succ_cons,List.count_cons,hL,hR,eq_comm]
  all_goals first | exact (hR _ _).symm.trans (hL _ _) | exact (hL _ _).symm.trans (hR _ _)


theorem triple_deck_le_three (a b c:A) (p:List A) (hp:p.length≤2) :
    dc [a,b,c] p≤3 := by
  calc
    dc [a,b,c] p ≤ ([a,b,c].sublistsLen p.length).length :=
      List.count_le_length
    _ = Nat.choose 3 p.length := by simp
    _ ≤ 3 := by
      have hlen:(p.length=0 ∨ p.length=1 ∨ p.length=2) := by omega
      rcases hlen with hl|hl|hl <;> rw [hl] <;> decide

theorem maltsev_triple_good_modulus (m:A→A→A→A)
    (hL:∀ a b,m a a b=b) (hR:∀ a b,m a b b=a)
    (a b c d e f:A) {N:ℕ} (hN:N=2 ∨ 4≤N)
    (h:∀ p:List A,p.length≤2→dc [a,b,c] p%N=dc [d,e,f] p%N) :
    m a b c=m d e f := by
  apply maltsev_triple_mod_two m hL hR
  intro p hp
  rcases hN with rfl|hn
  · exact h p hp
  · have he:=h p hp
    have hl : dc [a,b,c] p < N := by
      have := triple_deck_le_three a b c p hp
      omega
    have hr : dc [d,e,f] p < N := by
      have := triple_deck_le_three d e f p hp
      omega
    rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] at he
    rw [he]

theorem triple_of_length (w:List A) (h:w.length=3) :
    ∃ a b c:A,w=[a,b,c] := by
  rcases w with -|⟨a,w⟩
  · simp at h
  rcases w with -|⟨b,w⟩
  · simp at h
  rcases w with -|⟨c,w⟩
  · simp at h
  cases w with
  | nil => exact ⟨a,b,c,rfl⟩
  | cons d w => simp at h

#print axioms triple_perm
#print axioms maltsev_triple_mod_two
#print axioms maltsev_triple_good_modulus
end P113ModTwoTriple
