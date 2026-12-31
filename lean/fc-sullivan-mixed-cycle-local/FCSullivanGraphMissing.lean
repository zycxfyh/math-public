/- STATIC CANDIDATE. Native Digraph non-neighbor bounds from the shortest
   actual embedded chordless cycle; no SCC/feedback-set terminal claimed. -/
import FCSullivanGraphCycle
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

noncomputable def nonNeighbors [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w v)
theorem mem_nonNeighbors [Fintype V] (G : Digraph V) (v w : V) :
    w ∈ nonNeighbors G v ↔ w ≠ v ∧ ¬ G.Adj v w ∧ ¬ G.Adj w v := by
  classical
  simp [nonNeighbors]

def innerMissingPositions {L : Nat} (i : Fin L) : Finset (Fin L) :=
  Finset.univ \ {i,cyclicNext i,cyclicPrev i}
noncomputable def innerMissing {L : Nat} (c : Fin L → V) (i : Fin L) : Finset V := by
  classical
  exact (innerMissingPositions i).image c

theorem inner_missing_card_lower {L : Nat} (c : Fin L → V) (hinj : Function.Injective c)
    (i : Fin L) : L-3 ≤ (innerMissing c i).card := by
  classical
  unfold innerMissing innerMissingPositions
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hcard : ({i,cyclicNext i,cyclicPrev i} : Finset (Fin L)).card ≤ 3 := Finset.card_le_three
  omega

theorem inner_missing_subset [Fintype V] {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) (i : Fin L) :
    innerMissing c i ⊆ nonNeighbors G (c i) := by
  classical
  intro v hv
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have hn : j ∉ ({i,cyclicNext i,cyclicPrev i} : Finset (Fin L)) :=
    (Finset.mem_sdiff.mp hj).2
  have h1 : j ≠ i := by intro he; exact hn (by simp [he])
  have h2 : j ≠ cyclicNext i := by intro he; exact hn (by simp [he])
  have h3 : j ≠ cyclicPrev i := by intro he; exact hn (by simp [he])
  apply (mem_nonNeighbors G (c i) (c j)).2
  refine ⟨fun he => h1 (hinj he), ?_, ?_⟩
  · intro he
    exact h2 (shortest_cycle_chordless h c hc i j he)
  · intro he
    have hp := congrArg cyclicPrev (shortest_cycle_chordless h c hc j i he)
    exact h3 (by simpa only [prev_next] using hp.symm)

theorem shortest_cycle_under_missing_cap [Fintype V] (G : Digraph V) (m : Nat)
    (hm : 6 ≤ m) (hf : OriginalFree G m) (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (hcyc : ∃ a, Relation.TransGen G.Adj a a) :
    ∃ L, (L = m+1 ∨ L = m+2) ∧ ShortestClosed G L ∧
      ∃ c : Fin L → V, Function.Injective c ∧
        (∀ i, G.Adj (c i) (c (cyclicNext i))) ∧
        (∀ i j, G.Adj (c i) (c j) → j = cyclicNext i) := by
  obtain ⟨L,h⟩ := shortest_closed_exists hcyc
  obtain ⟨c,hinj,hc⟩ := shortest_cycle_representation h
  let i : Fin L := ⟨0,h.1.1⟩
  have hlo := shortest_length_gt hf h
  have hu := (inner_missing_card_lower c hinj i).trans
    ((Finset.card_le_card (inner_missing_subset h c hinj hc i)).trans (hcap (c i)))
  refine ⟨L,?_ ,h,c,hinj,hc,shortest_cycle_chordless h c hc⟩
  omega

noncomputable def missingOnCycle (G : Digraph V) {L : Nat} (c : Fin L → V)
    (x : V) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i => ¬ G.Adj x (c i) ∧ ¬ G.Adj (c i) x)
theorem mem_missingOnCycle (G : Digraph V) {L : Nat} (c : Fin L → V) (x : V) (i : Fin L) :
    i ∈ missingOnCycle G c x ↔ ¬ G.Adj x (c i) ∧ ¬ G.Adj (c i) x := by
  classical
  simp [missingOnCycle]
theorem outside_not_inner {L : Nat} (c : Fin L → V) (i : Fin L) (x : V)
    (hx : ∀ j, x ≠ c j) : x ∉ innerMissing c i := by
  classical
  intro hh
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
  exact hx j hj.symm

/-- At L=m+1 a cycle vertex can miss at most one outside vertex, so
    the actual missing-index sets for distinct exterior vertices are disjoint. -/
theorem real_missing_sets_disjoint [Fintype V] {G : Digraph V} {m L : Nat}
    (hL : L=m+1) (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x y : V) (hxy : x ≠ y) (hx : ∀ i, x ≠ c i) (hy : ∀ i, y ≠ c i) :
    Disjoint (missingOnCycle G c x) (missingOnCycle G c y) := by
  classical
  apply Finset.disjoint_left.mpr
  intro i hix hiy
  obtain ⟨hx1,hx2⟩ := (mem_missingOnCycle G c x i).mp hix
  obtain ⟨hy1,hy2⟩ := (mem_missingOnCycle G c y i).mp hiy
  let S := innerMissing c i
  have hs := inner_missing_subset h c hinj hc i
  have hl := inner_missing_card_lower c hinj i
  have hxS : x ∉ S := outside_not_inner c i x hx
  have hyS : y ∉ S := outside_not_inner c i y hy
  have hxI : x ∉ insert y S := by simp [hxy,hxS]
  have hxn : x ∈ nonNeighbors G (c i) := (mem_nonNeighbors G (c i) x).2 ⟨hx i,hx2,hx1⟩
  have hyn : y ∈ nonNeighbors G (c i) := (mem_nonNeighbors G (c i) y).2 ⟨hy i,hy2,hy1⟩
  have hsub : insert x (insert y S) ⊆ nonNeighbors G (c i) := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hxn
    · exact hyn
    · exact hs hz
  have he : (insert x (insert y S)).card = S.card+2 := by
    rw [Finset.card_insert_of_notMem hxI, Finset.card_insert_of_notMem hyS]
  have hu := (Finset.card_le_card hsub).trans (hcap (c i))
  rw [he] at hu
  change L-3 ≤ S.card at hl
  omega

theorem missing_on_cycle_le [Fintype V] (G : Digraph V) {L : Nat} (c : Fin L → V)
    (hinj : Function.Injective c) (x : V) (hx : ∀ i, x ≠ c i) :
    (missingOnCycle G c x).card ≤ (nonNeighbors G x).card := by
  classical
  have hs : (missingOnCycle G c x).image c ⊆ nonNeighbors G x := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1,h2⟩ := (mem_missingOnCycle G c x i).mp hi
    exact (mem_nonNeighbors G x (c i)).2 ⟨(hx i).symm,h1,h2⟩
  have hh := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ hinj] at hh

noncomputable def outOnCycle (G : Digraph V) {L : Nat} (c : Fin L → V)
    (x : V) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i => G.Adj x (c i))
noncomputable def inOnCycle (G : Digraph V) {L : Nat} (c : Fin L → V)
    (x : V) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter (fun i => G.Adj (c i) x)

theorem actual_mixed_missing_lower {G : Digraph V} {L : Nat} (hL : 3 ≤ L)
    (h : ShortestClosed G L) (c : Fin L → V)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) (x : V)
    (ho : (outOnCycle G c x).Nonempty) (hi : (inOnCycle G c x).Nonempty) :
    L-3 ≤ (missingOnCycle G c x).card := by
  classical
  let O := outOnCycle G c x
  let I := inOnCycle G c x
  have hO (i : Fin L) (h : i ∈ O) : G.Adj x (c i) :=
    (Finset.mem_filter.mp h).2
  have hI (i : Fin L) (h : i ∈ I) : G.Adj (c i) x :=
    (Finset.mem_filter.mp h).2
  have hsum := original_mixed_card hL h c hc x O I ho hi hO hI
  have he : missingOnCycle G c x = Finset.univ \ (O ∪ I) := by
    ext i
    simp [missingOnCycle,O,I,outOnCycle,inOnCycle]
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_fin]
  have hu := Finset.card_union_le O I
  omega

theorem actual_mixed_unique [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1) (h : ShortestClosed G L) (c : Fin L → V)
    (hinj : Function.Injective c) (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1)
    (x y : V) (hx : ∀ i, x ≠ c i) (hy : ∀ i, y ≠ c i)
    (hxo : (outOnCycle G c x).Nonempty) (hxi : (inOnCycle G c x).Nonempty)
    (hyo : (outOnCycle G c y).Nonempty) (hyi : (inOnCycle G c y).Nonempty) :
    x = y := by
  classical
  by_contra hxy
  have hd := real_missing_sets_disjoint hL h c hinj hc hcap x y hxy hx hy
  have hl : 3 ≤ L := by omega
  have hxl := actual_mixed_missing_lower hl h c hc x hxo hxi
  have hyl := actual_mixed_missing_lower hl h c hc y hyo hyi
  exact two_large_missing_impossible (Finset.univ : Finset (Fin L))
    (missingOnCycle G c x) (missingOnCycle G c y)
    (by rw [Finset.card_fin]; omega) (Finset.subset_univ _) (Finset.subset_univ _)
    (by simpa only [Finset.card_fin] using hxl) (by simpa only [Finset.card_fin] using hyl) hd

end FCSullivanGraph
