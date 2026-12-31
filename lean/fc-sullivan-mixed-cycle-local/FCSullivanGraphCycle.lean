/- STATIC CANDIDATE, not compiled. Exact shortest closed walk -> actual
   embedded chordless directed cycle; previous local cyclicNext/Distance reused. -/
import FCSullivanGraphWalk
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

def advance {L : Nat} (i : Fin L) (k : Nat) : Fin L :=
  ⟨if i.val+k < L then i.val+k else
      if i.val+k-L < L then i.val+k-L else 0, by
    have hi := i.isLt
    split_ifs <;> omega⟩

theorem advance_zero {L : Nat} (i : Fin L) : advance i 0 = i := by
  apply Fin.ext
  simp [advance,i.isLt]

/-- Only steps k<L are used, so there can be at most one wrap. -/
theorem advance_step {L : Nat} (i : Fin L) {k : Nat} (hk : k < L) :
    advance i (k+1) = cyclicNext (advance i k) := by
  apply Fin.ext
  have hi := i.isLt
  simp only [advance,cyclicNext]
  split_ifs <;> omega

theorem distance_lt_length {L : Nat} (i j : Fin L) : forwardDistance i j < L := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [forwardDistance]
  split_ifs <;> omega

theorem advance_distance {L : Nat} (i j : Fin L) : advance i (forwardDistance i j) = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp only [advance,forwardDistance]
  split_ifs <;> omega

/-- If distance from j back to i needs at least L-1 edges, j is
    precisely the forward successor of i. -/
theorem distance_max_successor {L : Nat} (i j : Fin L)
    (h : L ≤ forwardDistance j i + 1) : j = cyclicNext i := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  simp only [forwardDistance] at h
  simp only [cyclicNext]
  split_ifs at h ⊢ <;> omega

theorem cycle_segment {G : Digraph V} {L : Nat} (c : Fin L → V)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) (i j : Fin L) :
    WalkLen G (forwardDistance i j) (c i) (c j) := by
  refine ⟨fun k => c (advance i k), by change c (advance i 0) = c i; rw [advance_zero], by change c (advance i (forwardDistance i j)) = c j; rw [advance_distance], ?_⟩
  intro k hk
  change G.Adj (c (advance i k)) (c (advance i (k+1)))
  rw [advance_step i (hk.trans (distance_lt_length i j))]
  exact hc (advance i k)

theorem actual_cycle_orbit {L : Nat} (i j : Fin L) :
    Relation.ReflTransGen (fun a b => cyclicNext a = b) i j := by
  let G : Digraph (Fin L) := ⟨fun a b => cyclicNext a = b⟩
  exact walk_reaches (cycle_segment (G := G) id (fun _ => rfl) i j)

/-- A shortest positive closed walk has distinct entries before its endpoint
    and really follows the positive cyclic successor, with no omitted edges. -/
theorem shortest_cycle_representation {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) :
    ∃ c : Fin L → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (cyclicNext i)) := by
  obtain ⟨hpos,a,hw⟩ := h.1
  obtain ⟨p,h0,hL,hs⟩ := hw
  let c : Fin L → V := fun i => p i.val
  have nodup : ∀ i j : Nat, i < j → j < L → p i ≠ p j := by
    intro i j hij hj eq
    have he : i+(j-i) = j := by omega
    have hsmall : WalkLen G (j-i) (p i) (p i) := by
      refine ⟨fun k => p (i+k), by simp, ?_, ?_⟩
      · change p (i+(j-i)) = p i
        rw [he,← eq]
      · intro k hk
        have hlt : i+k < L := by omega
        simpa only [Nat.add_assoc] using hs (i+k) hlt
    have hmin := h.2 (j-i) (by omega) ⟨p i,hsmall⟩
    omega
  refine ⟨c,?_ ,?_⟩
  · intro i j hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change p i.val = p j.val at hij
    rcases lt_trichotomy i.val j.val with hr | hr | hr
    · exact False.elim (nodup i.val j.val hr hj hij)
    · exact hr
    · exact False.elim (nodup j.val i.val hr hi hij.symm)
  · intro i
    have hi := i.isLt
    by_cases hn : i.val+1 < L
    · simpa [c,cyclicNext,hn] using hs i.val hi
    · have hend : i.val+1 = L := by omega
      simpa [c,cyclicNext,hn,hend,h0,hL] using hs i.val hi

theorem shortest_cycle_chordless {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) :
    ∀ i j, G.Adj (c i) (c j) → j = cyclicNext i := by
  intro i j he
  have hp : WalkLen G (forwardDistance j i + 1) (c j) (c j) :=
    walk_snoc (cycle_segment c hc j i) he
  exact distance_max_successor i j (h.2 _ (by omega) ⟨c j,hp⟩)

/-- Original orientation of mixed-neighbor distance, obtained from an
    actual shortest walk, not a premise posited by the local lemma. -/
theorem actual_mixed_distance {G : Digraph V} {L : Nat} (h : ShortestClosed G L)
    (c : Fin L → V) (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (x : V) (o i : Fin L) (ho : G.Adj x (c o)) (hi : G.Adj (c i) x) :
    L-2 ≤ forwardDistance o i := by
  have hw := walk_snoc (walk_cons ho (cycle_segment c hc o i)) hi
  have hmin := h.2 (forwardDistance o i+1+1) (by omega) ⟨x,hw⟩
  omega

theorem original_mixed_card {G : Digraph V} {L : Nat} (hL : 3 ≤ L) (h : ShortestClosed G L)
    (c : Fin L → V) (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (x : V) (O I : Finset (Fin L)) (hO : O.Nonempty) (hI : I.Nonempty)
    (ho : ∀ o ∈ O, G.Adj x (c o)) (hi : ∀ i ∈ I, G.Adj (c i) x) :
    O.card+I.card ≤ 3 :=
  cycle_mixed_card hL O I hO hI (fun i hi' o ho' =>
    actual_mixed_distance h c hc x o i (ho o ho') (hi i hi'))

end FCSullivanGraph
