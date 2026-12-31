/- STATIC, uncompiled. Exact native vertex levels from the already
   qualified exterior and four-window theorems, no SCC framework. -/
import FCSullivanGraphWindow
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

noncomputable def graphLevel (G : Digraph V) {L : Nat} (c : Fin L → V) (v : V) : Nat := by
  classical
  exact if (∃ i, v = c i) then 1
    else if (∀ i, ¬ G.Adj (c i) v) then 0
    else if (∀ i, ¬ G.Adj v (c i)) then 2 else 1

theorem cycle_level_one (G : Digraph V) {L : Nat} (c : Fin L → V) (i : Fin L) :
    graphLevel G c (c i) = 1 := by
  classical
  have he : ∃ j, c i = c j := ⟨i,rfl⟩
  simp [graphLevel,he]

/-- Each vertex is on the cycle, purely sending, mixed, or purely receiving.
    The actual cap already implies that no outside vertex has neither
    incoming nor outgoing attachments (outside_has_neighbor). -/
theorem graph_level_cases (G : Digraph V) {L : Nat} (c : Fin L → V) (v : V) :
    (graphLevel G c v = 1 ∧ ∃ i, v = c i) ∨
    (graphLevel G c v = 0 ∧ (∀ i, v ≠ c i) ∧ (∀ i, ¬ G.Adj (c i) v)) ∨
    (graphLevel G c v = 1 ∧ (∀ i, v ≠ c i) ∧
      (outOnCycle G c v).Nonempty ∧ (inOnCycle G c v).Nonempty) ∨
    (graphLevel G c v = 2 ∧ (∀ i, v ≠ c i) ∧ (∀ i, ¬ G.Adj v (c i))) := by
  classical
  by_cases he : ∃ i, v=c i
  · exact Or.inl ⟨by simp [graphLevel,he],he⟩
  have hx : ∀ i, v ≠ c i := fun i hi => he ⟨i,hi⟩
  by_cases hI : ∀ i, ¬ G.Adj (c i) v
  · exact Or.inr (Or.inl ⟨by simp [graphLevel,he,hI],hx,hI⟩)
  by_cases hO : ∀ i, ¬ G.Adj v (c i)
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [graphLevel,he,hI,hO],hx,hO⟩))
  have hi : (inOnCycle G c v).Nonempty := by
    by_contra hn
    apply hI
    intro i hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have ho : (outOnCycle G c v).Nonempty := by
    by_contra hn
    apply hO
    intro i hi
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact Or.inr (Or.inr (Or.inl ⟨by simp [graphLevel,he,hI,hO],hx,ho,hi⟩))

/-- A genuinely mixed exterior vertex can only occur at L=m+1:
    at L=m+2 the missing budget leaves it adjacent to the entire cycle,
    contradicting the actual mixed bound. -/
theorem mixed_forces_shorter [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x : V) (hx : ∀ i, x ≠ c i)
    (ho : (outOnCycle G c x).Nonempty) (hi : (inOnCycle G c x).Nonempty) :
    L=m+1 := by
  classical
  rcases hL with hL | hL
  · exact hL
  · have hz : missingOnCycle G c x = ∅ := by
      ext i
      simp only [Finset.notMem_empty,iff_false]
      intro hm
      obtain ⟨hn1,hn2⟩ := (mem_missingOnCycle G c x i).mp hm
      rcases saturated_outside_adjacent ‹6 ≤ m› hL h c hinj hc hcap x hx i with he|he
      · exact hn1 he
      · exact hn2 he
    have hl := actual_mixed_missing_lower (by omega : 3 ≤ L) h c hc x ho hi
    rw [hz,Finset.card_empty] at hl
    omega

/-- No actual arc decreases level. The only nontrivial cases are precisely
    the already verified pure-backwards and two mixed-backwards results. -/
theorem graph_level_mono [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x y : V) (he : G.Adj x y) : graphLevel G c x ≤ graphLevel G c y := by
  rcases graph_level_cases G c x with
      ⟨hxl,hxc⟩ | ⟨hxl,hxo,hxp⟩ | ⟨hxl,hxo,hxO,hxI⟩ | ⟨hxl,hxo,hxp⟩ <;>
    rcases graph_level_cases G c y with
      ⟨hyl,hyc⟩ | ⟨hyl,hyo,hyp⟩ | ⟨hyl,hyo,hyO,hyI⟩ | ⟨hyl,hyo,hyp⟩ <;>
    try omega
  · obtain ⟨i,rfl⟩ := hxc
    exact False.elim (hyp i he)
  · have hxa : x ≠ y := by intro hh; subst y; omega
    have hL' := mixed_forces_shorter hm hL h c hinj hc hcap x hxo hxO hxI
    exact False.elim ((actual_no_mixed_to_sending hm hL' h c hinj hc hcap
      x y hxa hxo hyo hxO hxI hyp) he)
  · obtain ⟨i,rfl⟩ := hyc
    exact False.elim (hxp i he)
  · have hyx : y ≠ x := by intro hh; subst y; omega
    exact False.elim ((actual_no_receiving_to_sending hm hL h c hinj hc hcap
      y x hyx hyo hxo hyp hxp) he)
  · have hyx : y ≠ x := by intro hh; subst y; omega
    have hL' := mixed_forces_shorter hm hL h c hinj hc hcap y hyo hyO hyI
    exact False.elim ((actual_no_receiving_to_mixed hm hL' h c hinj hc hcap
      y x hyx hyo hxo hyO hyI hxp) he)

/-- Native reachability is unbounded-length. Every vertex mutually
    reachable with the actual cycle must either lie on it or be mixed. -/
theorem cycle_mutual_reach_middle [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x : V) (i : Fin L)
    (h1 : Relation.ReflTransGen G.Adj x (c i))
    (h2 : Relation.ReflTransGen G.Adj (c i) x) :
    (∃ j, x=c j) ∨ ((∀ j, x≠c j) ∧
      (outOnCycle G c x).Nonempty ∧ (inOnCycle G c x).Nonempty) := by
  have he := mutual_reach_equal_level G.Adj (graphLevel G c)
    (graph_level_mono hm hL h c hinj hc hcap) h1 h2
  have hone : graphLevel G c x = 1 := he.trans (cycle_level_one G c i)
  rcases graph_level_cases G c x with
      ⟨_,hxc⟩ | ⟨hxl,_,_⟩ | ⟨_,hxo,hxO,hxI⟩ | ⟨hxl,_,_⟩
  · exact Or.inl hxc
  · omega
  · exact Or.inr ⟨hxo,hxO,hxI⟩
  · omega

end FCSullivanGraph
