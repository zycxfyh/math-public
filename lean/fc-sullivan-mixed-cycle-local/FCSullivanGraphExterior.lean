/- STATIC, uncompiled. First actual-graph consumer of the qualified
   GraphMissing module. No SCC/feedback counting theorem here. -/
import FCSullivanGraphMissing
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

/-- A shortest cycle with the largest possible length uses all of each
    cycle vertex's missing-neighbor budget. -/
theorem saturated_outside_adjacent [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x : V) (hx : ∀ j, x ≠ c j) (i : Fin L) :
    G.Adj x (c i) ∨ G.Adj (c i) x := by
  classical
  by_contra hnone
  have hx1 : ¬ G.Adj x (c i) := fun he => hnone (Or.inl he)
  have hx2 : ¬ G.Adj (c i) x := fun he => hnone (Or.inr he)
  have hxn : x ∈ nonNeighbors G (c i) :=
    (mem_nonNeighbors G (c i) x).2 ⟨hx i,hx2,hx1⟩
  let S := innerMissing c i
  have hS := inner_missing_subset h c hinj hc i
  have hl := inner_missing_card_lower c hinj i
  have hxS : x ∉ S := outside_not_inner c i x hx
  have hsub : insert x S ⊆ nonNeighbors G (c i) := by
    intro v hv
    simp only [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hxn
    · exact hS hv
  have hu := (Finset.card_le_card hsub).trans (hcap (c i))
  rw [Finset.card_insert_of_notMem hxS] at hu
  change L-3 ≤ S.card at hl
  omega

theorem outside_has_neighbor [Fintype V] (G : Digraph V) {m L : Nat}
    (hm : m < L) (c : Fin L → V) (hinj : Function.Injective c)
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x : V) (hx : ∀ i, x ≠ c i) :
    ∃ i, G.Adj x (c i) ∨ G.Adj (c i) x := by
  classical
  by_contra hn
  have hall : missingOnCycle G c x = Finset.univ := by
    ext i
    constructor
    · exact fun _ => Finset.mem_univ i
    · intro _
      apply (mem_missingOnCycle G c x i).2
      exact ⟨fun he => hn ⟨i,Or.inl he⟩,fun he => hn ⟨i,Or.inr he⟩⟩
  have hu := (missing_on_cycle_le G c hinj x hx).trans (hcap x)
  rw [hall,Finset.card_fin] at hu
  omega

/-- At the shorter possible length, a mixed exterior vertex leaves at
    most three missing indices for every other exterior vertex. -/
theorem other_missing_le_three [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x y : V) (hxy : x ≠ y) (hx : ∀ i, x ≠ c i) (hy : ∀ i, y ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty) :
    (missingOnCycle G c y).card ≤ 3 := by
  classical
  have hd := real_missing_sets_disjoint hL h c hinj hc hcap x y hxy hx hy
  have hl := actual_mixed_missing_lower (by omega : 3 ≤ L) h c hc x hxo hxi
  have hu : ((missingOnCycle G c x) ∪ (missingOnCycle G c y)).card ≤ L := by
    have hu := Finset.card_le_card (Finset.subset_univ
      ((missingOnCycle G c x) ∪ (missingOnCycle G c y)))
    simpa only [Finset.card_fin] using hu
  rw [Finset.card_union_of_disjoint hd] at hu
  omega

theorem shortest_forbids_triangle {G : Digraph V} {L : Nat}
    (hL : 3 < L) (h : ShortestClosed G L) (a b d : V)
    (hab : G.Adj a b) (hbd : G.Adj b d) (hda : G.Adj d a) : False := by
  have hw : WalkLen G 3 a a :=
    walk_snoc (walk_snoc (walk_snoc (walk_refl G a) hab) hbd) hda
  have hmin := h.2 3 (by decide) ⟨a,hw⟩
  omega

theorem shortest_forbids_four {G : Digraph V} {L : Nat}
    (hL : 4 < L) (h : ShortestClosed G L) (a b d e : V)
    (hab : G.Adj a b) (hbd : G.Adj b d) (hde : G.Adj d e)
    (hea : G.Adj e a) : False := by
  have hw : WalkLen G 4 a a :=
    walk_snoc (walk_snoc (walk_snoc (walk_snoc (walk_refl G a) hab) hbd) hde) hea
  have hmin := h.2 4 (by decide) ⟨a,hw⟩
  omega

/-- Pure outgoing a, pure incoming b, distinct exterior vertices.
    Actual missing-neighbor cap supplies coverage; the old orbit theorem
    now excludes the backwards edge without additional premises. -/
theorem actual_no_receiving_to_sending [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (a b : V) (hab : a ≠ b) (ha : ∀ i, a ≠ c i) (hb : ∀ i, b ≠ c i)
    (haPure : ∀ i, ¬ G.Adj (c i) a) (hbPure : ∀ i, ¬ G.Adj b (c i)) :
    ¬ G.Adj b a := by
  classical
  have hmL : m < L := by rcases hL with hL | hL <;> omega
  obtain ⟨i,hai⟩ := outside_has_neighbor G hmL c hinj hcap a ha
  obtain ⟨j,hbj⟩ := outside_has_neighbor G hmL c hinj hcap b hb
  have haO : ∃ i, G.Adj a (c i) := ⟨i,hai.resolve_right (haPure i)⟩
  have hbI : ∃ i, G.Adj (c i) b := ⟨j,hbj.resolve_left (hbPure j)⟩
  have hcover : ∀ i, G.Adj a (c i) ∨ G.Adj (c i) b := by
    intro i
    rcases hL with hL | hL
    · by_contra hn
      have hd := real_missing_sets_disjoint hL h c hinj hc hcap a b hab ha hb
      have hma : i ∈ missingOnCycle G c a :=
        (mem_missingOnCycle G c a i).2 ⟨fun he => hn (Or.inl he),haPure i⟩
      have hmb : i ∈ missingOnCycle G c b :=
        (mem_missingOnCycle G c b i).2 ⟨hbPure i,fun he => hn (Or.inr he)⟩
      exact (Finset.disjoint_left.mp hd) hma hmb
    · exact Or.inl ((saturated_outside_adjacent hm hL h c hinj hc hcap a ha i).resolve_right (haPure i))
  exact no_backward_exterior_edge G.Adj cyclicNext c actual_cycle_orbit hc
    (shortest_forbids_triangle (by omega) h) (shortest_forbids_four (by omega) h)
    a b haO hbI hcover
end FCSullivanGraph
