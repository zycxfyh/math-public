/- STATIC, uncompiled. Use one singleton attachment side of a mixed
   vertex, avoiding any enumeration or cardinality of return arcs. -/
import FCSullivanGraphStrongOrder
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

def cutRank {L : Nat} (k i : Fin L) : Nat :=
  forwardDistance (cyclicNext k) i

theorem cut_rank_next {L : Nat} (k i : Fin L) (hne : i≠k) :
    cutRank k (cyclicNext i) = cutRank k i+1 := by
  have hi := i.isLt
  have hk := k.isLt
  have hne' : i.val≠k.val := fun he => hne (Fin.ext he)
  simp only [cutRank,cyclicNext,forwardDistance]
  split_ifs <;> omega

theorem cut_rank_at_cut {L : Nat} (k : Fin L) (hL : 2 ≤ L) :
    cutRank k k = L-1 := by
  have hk := k.isLt
  simp only [cutRank,cyclicNext,forwardDistance]
  split_ifs <;> omega

theorem cut_rank_before_cut {L : Nat} (k i : Fin L) (hne : i≠k) :
    cutRank k i < L-1 := by
  have hi := i.isLt
  have hk := k.isLt
  have hne' : i.val≠k.val := fun he => hne (Fin.ext he)
  simp only [cutRank,cyclicNext,forwardDistance]
  split_ifs <;> omega

theorem forward_distance_pos {L : Nat} (i j : Fin L) (hne : i≠j) :
    0 < forwardDistance i j := by
  have hi := i.isLt
  have hj := j.isLt
  have hne' : i.val≠j.val := fun he => hne (Fin.ext he)
  simp only [forwardDistance]
  split_ifs <;> omega

/-- With both attachment sides nonempty and their cardinalities summing
    to at most three, one side is a singleton. No directed digon is
    possible. If the in-side is singleton start the linear cycle there;
    if the out-side is singleton end the linear cycle there.
    Then a threshold between all incoming and outgoing ranks exists. -/
theorem mixed_cut_rank_threshold {G : Digraph V} {L : Nat} (hL : 7 ≤ L)
    (h : ShortestClosed G L) (c : Fin L → V)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) (x : V)
    (hO : (outOnCycle G c x).Nonempty) (hI : (inOnCycle G c x).Nonempty) :
    ∃ (k : Fin L) (B : Nat),
      (∀ i ∈ inOnCycle G c x, cutRank k i ≤ B) ∧
      (∀ o ∈ outOnCycle G c x, B < cutRank k o) := by
  classical
  let I := inOnCycle G c x
  let O := outOnCycle G c x
  have hIedge (i : Fin L) (h : i ∈ I) : G.Adj (c i) x := (Finset.mem_filter.mp h).2
  have hOedge (o : Fin L) (h : o ∈ O) : G.Adj x (c o) := (Finset.mem_filter.mp h).2
  have hsum := original_mixed_card (by omega : 3 ≤ L) h c hc x O I hO hI hOedge hIedge
  have hposO : 0 < O.card := Finset.card_pos.mpr hO
  have hposI : 0 < I.card := Finset.card_pos.mpr hI
  have hd (i : Fin L) (hi : i ∈ I) (o : Fin L) (ho : o ∈ O) : i ≠ o := by
    intro he
    subst o
    have hw : WalkLen G 2 x x :=
      walk_snoc (walk_snoc (walk_refl G x) (hOedge i ho)) (hIedge i hi)
    have hh := h.2 2 (by decide) ⟨x,hw⟩
    omega
  by_cases hIs : I.card ≤ 1
  · obtain ⟨i,hi⟩ := hI
    refine ⟨cyclicPrev i,0,?_ ,?_⟩
    · intro j hj
      have he := (Finset.card_le_one.mp hIs) j hj i hi
      rw [he]
      simp [cutRank,next_prev,forwardDistance]
    · intro o ho
      simpa [cutRank,next_prev] using forward_distance_pos i o (hd i hi o ho)
  · have hOs : O.card ≤ 1 := by omega
    obtain ⟨o,ho⟩ := hO
    refine ⟨o,L-2,?_ ,?_⟩
    · intro i hi
      have hh := cut_rank_before_cut o i (hd i hi o ho)
      omega
    · intro j hj
      have he := (Finset.card_le_one.mp hOs) j hj o ho
      rw [he,cut_rank_at_cut o (by omega)]
      omega

end FCSullivanGraph
