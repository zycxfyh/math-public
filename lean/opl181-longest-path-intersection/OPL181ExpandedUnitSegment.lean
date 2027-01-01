import OPL181Enum

namespace OPL181

def unitStep (a b : Nat) : Prop := b = a+1 ∨ a = b+1
def stepUp (a b : Nat) : Prop := b = a+1
def stepDown (a b : Nat) : Prop := a = b+1

/-- No repeated coordinate permits a reversal along a single chain. -/
theorem unit_up (r : List Nat) : ∀ a b : Nat, stepUp a b →
    (a::b::r).Nodup → (a::b::r).IsChain unitStep →
    (a::b::r).IsChain stepUp := by
  induction r with
  | nil =>
    intro a b hab _ _
    exact List.isChain_cons_cons.mpr ⟨hab,List.isChain_singleton b⟩
  | cons c r ih =>
    intro a b hab hn hc
    have ht := (List.isChain_cons_cons.mp hc).2
    have hbc := (List.isChain_cons_cons.mp ht).1
    have hbc' : stepUp b c := by
      rcases hbc with h|h
      · exact h
      · have hab' : b = a+1 := hab
        have h' : a = c := by omega
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [h']))
    exact List.isChain_cons_cons.mpr
      ⟨hab,ih b c hbc' (List.nodup_cons.mp hn).2 ht⟩

theorem unit_down (r : List Nat) : ∀ a b : Nat, stepDown a b →
    (a::b::r).Nodup → (a::b::r).IsChain unitStep →
    (a::b::r).IsChain stepDown := by
  induction r with
  | nil =>
    intro a b hab _ _
    exact List.isChain_cons_cons.mpr ⟨hab,List.isChain_singleton b⟩
  | cons c r ih =>
    intro a b hab hn hc
    have ht := (List.isChain_cons_cons.mp hc).2
    have hbc := (List.isChain_cons_cons.mp ht).1
    have hbc' : stepDown b c := by
      rcases hbc with h|h
      · have hab' : a = b+1 := hab
        have h' : a = c := by omega
        exact False.elim ((List.nodup_cons.mp hn).1 (by simp [h']))
      · exact h
    exact List.isChain_cons_cons.mpr
      ⟨hab,ih b c hbc' (List.nodup_cons.mp hn).2 ht⟩

theorem unit_direction (p : List Nat) (hn : p.Nodup)
    (hc : p.IsChain unitStep) :
    p.IsChain stepUp ∨ p.IsChain stepDown := by
  cases p with
  | nil => exact Or.inl List.isChain_nil
  | cons a p =>
    cases p with
    | nil => exact Or.inl (List.isChain_singleton a)
    | cons b r =>
      rcases (List.isChain_cons_cons.mp hc).1 with h|h
      · exact Or.inl (unit_up r a b h hn hc)
      · exact Or.inr (unit_down r a b h hn hc)

theorem up_length (r : List Nat) : ∀ a b : Nat,
    (a::(r++[b])).IsChain stepUp → b = a+r.length+1 := by
  induction r with
  | nil =>
    intro a b h
    have he : stepUp a b := (List.isChain_cons_cons.mp h).1
    simpa [stepUp] using he
  | cons c r ih =>
    intro a b h
    have h' : (a::c::(r++[b])).IsChain stepUp := h
    obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp h'
    have he : c=a+1 := h₁
    have ht := ih c b h₂
    simp only [List.length_cons]
    omega

theorem down_length (r : List Nat) : ∀ a b : Nat,
    (a::(r++[b])).IsChain stepDown → a = b+r.length+1 := by
  induction r with
  | nil =>
    intro a b h
    have he : stepDown a b := (List.isChain_cons_cons.mp h).1
    simpa [stepDown] using he
  | cons c r ih =>
    intro a b h
    have h' : (a::c::(r++[b])).IsChain stepDown := h
    obtain ⟨h₁,h₂⟩ := List.isChain_cons_cons.mp h'
    have he : a=c+1 := h₁
    have ht := ih c b h₂
    simp only [List.length_cons]
    omega

theorem unit_segment_distance (a b : Nat) (r : List Nat)
    (hn : (a::(r++[b])).Nodup) (hc : (a::(r++[b])).IsChain unitStep) :
    (b = a+r.length+1) ∨ (a = b+r.length+1) := by
  rcases unit_direction _ hn hc with h|h
  · exact Or.inl (up_length r a b h)
  · exact Or.inr (down_length r a b h)

/-- A complete traversal of one chain: either orientation has exactly w edges. -/
theorem unit_full_chain (w a b : Nat) (r : List Nat)
    (he : (a=0 ∧ b=w) ∨ (a=w ∧ b=0))
    (hn : (a::(r++[b])).Nodup) (hc : (a::(r++[b])).IsChain unitStep) :
    r.length+1 = w := by
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases unit_segment_distance a b r hn hc with h'|h' <;> omega

/-- A terminal segment ends strictly inside the chain, not at its other core endpoint. -/
theorem unit_proper_chain (w a b : Nat) (r : List Nat)
    (ha : a=0 ∨ a=w) (hb0 : 0<b) (hbw : b<w)
    (hn : (a::(r++[b])).Nodup) (hc : (a::(r++[b])).IsChain unitStep) :
    r.length+1 ≤ w-1 := by
  rcases ha with h|h <;> rcases unit_segment_distance a b r hn hc with h'|h' <;> omega

end OPL181
