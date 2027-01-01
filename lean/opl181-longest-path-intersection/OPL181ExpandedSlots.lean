import OPL181ExpandedEdgeTrace

namespace OPL181

/-- Prefix allocation of finite blocks with no overlap; zero-width blocks
    are allowed. The count function is total on Nat, but all codes are bounded. -/
def prefixSlots (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSlots f n + f n

theorem prefixSlots_mono (f : Nat → Nat) (m n : Nat) (h : m≤n) :
    prefixSlots f m ≤ prefixSlots f n := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m≤n
    · have hm' := ih hm
      change prefixSlots f m ≤ prefixSlots f n + f n
      omega
    · have e : m=n+1 := by omega
      subst m
      exact Nat.le_refl _

theorem prefixSlot_lt (f : Nat → Nat) (i n k : Nat)
    (hi : i<n) (hk : k<f i) :
    prefixSlots f i+k < prefixSlots f n := by
  have h := prefixSlots_mono f (i+1) n (by omega)
  change prefixSlots f i + f i ≤ prefixSlots f n at h
  omega

theorem prefixSlot_unique (f : Nat → Nat) (i j k l : Nat)
    (hk : k<f i) (hl : l<f j)
    (he : prefixSlots f i+k = prefixSlots f j+l) :
    i=j ∧ k=l := by
  have hij : i=j := by
    by_contra hne
    have h : i<j ∨ j<i := by omega
    rcases h with h|h
    · have h' := prefixSlot_lt f i j k h hk
      omega
    · have h' := prefixSlot_lt f j i l h hl
      omega
  subst j
  exact ⟨rfl,by omega⟩

theorem prefixSlot_cover (f : Nat → Nat) (n : Nat) :
    ∀ q : Nat, q<prefixSlots f n →
      ∃ i<n, ∃ k<f i, q=prefixSlots f i+k := by
  induction n with
  | zero =>
    intro q h
    simp [prefixSlots] at h
  | succ n ih =>
    intro q h
    by_cases hq : q<prefixSlots f n
    · obtain ⟨i,hi,k,hk,he⟩ := ih q hq
      exact ⟨i,by omega,k,hk,he⟩
    · change q<prefixSlots f n+f n at h
      exact ⟨n,by omega,q-prefixSlots f n,by omega,by omega⟩

end OPL181
