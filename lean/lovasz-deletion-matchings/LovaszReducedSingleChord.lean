import LovaszReducedParityTransport
import LovaszConsecutivePairing

namespace LovaszMin.ReducedIntervalMate
open Classical
noncomputable section

/-- If there is no same-parity chord, every mate is an adjacent path
vertex. The omitted odd-index vertex makes a path-only matching
impossible: stepping from the left endpoint forces consecutive pairs
until the omitted vertex. -/
theorem odd_has_chord {n : Nat} {s : Fin n} (M : ReducedMate n s)
    (hs : parity s=1) : ∃ i j,chord M i j := by
  by_contra hh
  have hstep (x : Fin n) (hx : x≠s) : pathStep x (M.mate x) := by
    rcases M.stepOrSame x hx with h|h
    · exact h
    · exfalso
      have hne := M.noFixed x hx
      have hneq : x.val ≠ (M.mate x).val := fun he=>hne (Fin.ext he.symm)
      by_cases hlt:x.val<(M.mate x).val
      · exact hh ⟨x,M.mate x,⟨hx,hlt,rfl,h⟩⟩
      · exact hh ⟨M.mate x,x,⟨M.retained x hx,by omega,M.involutive x hx,h.symm⟩⟩
  have hf : ∀ k (hk:2*k<s.val),
      (M.mate ⟨2*k,hk.trans s.isLt⟩).val=2*k+1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      let x : Fin n := ⟨0,by omega⟩
      have hx : x≠s := by intro he; have := congrArg Fin.val he; dsimp [x] at this; omega
      have h := hstep x hx
      change (M.mate x).val=1
      unfold pathStep at h
      change 0+1=(M.mate x).val ∨ (M.mate x).val+1=0 at h
      omega
    | succ k ih =>
      intro hk
      let x : Fin n := ⟨2*(k+1),hk.trans s.isLt⟩
      let z : Fin n := ⟨2*k,by omega⟩
      have hx : x≠s := by intro he; have := congrArg Fin.val he; dsimp [x] at this; omega
      have hz : z≠s := by intro he; have := congrArg Fin.val he; dsimp [z] at this; omega
      have hprev : (M.mate z).val=2*k+1 := ih (by omega)
      have h := hstep x hx
      unfold pathStep at h
      change (M.mate x).val=2*(k+1)+1
      rcases h with h|h
      · exact h.symm
      · have hsame : M.mate x=M.mate z := Fin.ext (by change (M.mate x).val+1=2*(k+1) at h; omega)
        have hcontra : x=z := (M.involutive x hx).symm.trans
          ((congrArg M.mate hsame).trans (M.involutive z hz))
        have hval := congrArg Fin.val hcontra
        change 2*(k+1)=2*k at hval
        omega
  let k := s.val/2
  have hk : 2*k<s.val := by unfold k; unfold parity at hs; omega
  let x : Fin n := ⟨2*k,hk.trans s.isLt⟩
  have hx : x≠s := by intro he; have := congrArg Fin.val he; dsimp [x] at this; omega
  have he : M.mate x=s := Fin.ext (by have h := hf k hk; change (M.mate x).val=2*k+1 at h; unfold k at h; unfold parity at hs; omega)
  exact M.retained x hx he

theorem shortest_even_chord {n : Nat} {s : Fin n} (M : ReducedMate n s)
    (hs : parity s=1) :
    ∃ a b,chord M a b ∧ inside a b s ∧ parity a=0 ∧ parity b=0 := by
  have hex : ∃ d : Nat,∃ a b,chord M a b ∧ b.val-a.val=d := by
    obtain ⟨a,b,h⟩ := odd_has_chord M hs
    exact ⟨_,a,b,h,rfl⟩
  obtain ⟨a,b,hc,hlen⟩ := Nat.find_spec hex
  have hmin (i j : Fin n) (h : chord M i j) : b.val-a.val≤j.val-i.val := by
    rw [hlen]
    exact Nat.find_min' hex ⟨i,j,h,rfl⟩
  have ha := shortest_chord_even_if_odd M hs hc hmin
  exact ⟨a,b,hc,every_chord_spans M a b hc,ha,hc.2.2.2.symm.trans ha⟩

/-- On an odd path, the reduced mate satisfying the precise local
noninterlacing condition admits a replacement that uses no virtual
chord or one of its actual even-even chords. -/
theorem single_chord_replacement (m : Nat) {s : Fin (2*m+1)}
    (M : ReducedMate (2*m+1) s) :
    (∃ f,ConsecutivePair.Valid m s.val f ConsecutivePair.PathEdge) ∨
    (∃ a b : Fin (2*m+1),chord M a b ∧ inside a b s ∧ parity a=0 ∧ parity b=0 ∧
      ConsecutivePair.Valid m s.val (ConsecutivePair.chordMate a.val s.val b.val)
        (ConsecutivePair.OneChord a.val b.val)) := by
  by_cases h : s.val%2=0
  · exact Or.inl (ConsecutivePair.even_delete (by omega) h)
  · have hs : parity s=1 := by unfold parity; omega
    obtain ⟨a,b,hc,hi,ha,hb⟩ := shortest_even_chord M hs
    exact Or.inr ⟨a,b,hc,hi,ha,hb,
      ConsecutivePair.odd_delete_one_chord hi.1 hi.2 (by omega) ha hb hs⟩

#print axioms odd_has_chord
#print axioms shortest_even_chord
#print axioms single_chord_replacement

end
end LovaszMin.ReducedIntervalMate
