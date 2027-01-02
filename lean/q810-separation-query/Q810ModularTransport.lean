import Q810ModularOccupancy

namespace Q810.ModularChallenge
open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

theorem pad_free_no_neighbor (f : V → I) (Q : SimpleGraph I) (i : I)
    (p : Q810.Query (Q810.Part (blockSet f i)) × Finset V)
    (hE : p.2 ⊆ freeVertices f Q i) :
    ∀ z ∈ (Q810.padRaised (blockSet f i) p).kept, ¬ Q.Adj i (f z) := by
  intro z hz
  change z ∈ (Q810.Query.raise (blockSet f i) p.1).kept ∪ p.2 at hz
  rcases Finset.mem_union.mp hz with h | h
  · have he := (mem_blockSet f i z).mp (Q810.Query.raise_subset (blockSet f i) p.1 h)
    exact fun ha => ha.ne he.symm
  · exact ((mem_freeVertices f Q i z).mp (hE h)).2

theorem pad_free_connect (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : NoCrossAdd f Q G) (i : I)
    (p : Q810.Query (Q810.Part (blockSet f i)) × Finset V)
    (hE : p.2 ⊆ freeVertices f Q i) :
    Q810.connected G (Q810.padRaised (blockSet f i) p) ↔
      Q810.connected (G.induce (blockSet f i : Set V)) p.1 := by
  let A := blockSet f i
  have hE' : p.2 ⊆ Q810.opposite A := fun _ h => free_subset_opposite f Q i (hE h)
  have he : Q810.retainIn A (Q810.padRaised A p)
      (Q810.padRaised_left_in A p) (Q810.padRaised_right_in A p) = Q810.Query.raise A p.1 :=
    Q810.Query.ext_data rfl rfl (Q810.padRaised_inside A p hE')
  have hc := connected_retain_block f Q G hG i (Q810.padRaised A p)
    (Q810.padRaised_left_in A p) (Q810.padRaised_right_in A p)
    (pad_free_no_neighbor f Q i p hE)
  rw [he] at hc
  exact hc.trans (Q810.connected_raise G A p.1).symm

theorem mismatch_same_label (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : SameQuotient f Q H)
    {q : Q810.Query V} (hm : q ∈ Q810.mismatches G H) :
    f q.left = f q.right := by
  by_contra hn
  exact (Q810.mem_mismatches G H q).mp hm
    ((cross_query_iff_occupied f Q G hG q hn).trans
      (cross_query_iff_occupied f Q H hH q hn).symm)

theorem mismatch_no_neighbor (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : SameQuotient f Q H) (i : I)
    {q : Q810.Query V} (hm : q ∈ Q810.mismatches G H) (hl : f q.left = i) :
    ∀ z ∈ q.kept, ¬ Q.Adj i (f z) := by
  have hr : f q.right = i := (mismatch_same_label f Q G H hG hH hm).symm.trans hl
  intro z hz ha
  exact (Q810.mem_mismatches G H q).mp hm
    ⟨fun _ => connected_of_occupied_neighbor f Q H hH i q hl hr z hz ha,
     fun _ => connected_of_occupied_neighbor f Q G hG i q hl hr z hz ha⟩

theorem pad_free_injOn (f : V → I) (Q : SimpleGraph I) (i : I)
    (s : Finset (Q810.Query (Q810.Part (blockSet f i)))) :
    Set.InjOn (Q810.padRaised (blockSet f i))
      (↑(s ×ˢ (freeVertices f Q i).powerset) :
        Set (Q810.Query (Q810.Part (blockSet f i)) × Finset V)) := by
  have hs : s ×ˢ (freeVertices f Q i).powerset ⊆
      s ×ˢ (Q810.opposite (blockSet f i)).powerset := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr
      ⟨h1,Finset.mem_powerset.mpr (fun _ h => free_subset_opposite f Q i
        (Finset.mem_powerset.mp h2 h))⟩
  intro p hp q hq he
  exact Q810.padRaised_injOn (blockSet f i) s (hs hp) (hs hq) he

theorem pad_free_mismatch_subset (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : NoCrossAdd f Q G) (hH : NoCrossAdd f Q H) (i : I) :
    ((Q810.mismatches (G.induce (blockSet f i : Set V)) (H.induce (blockSet f i : Set V)) ×ˢ
      (freeVertices f Q i).powerset).image (Q810.padRaised (blockSet f i))) ⊆
      (Q810.mismatches G H).filter (fun q => f q.left = i) := by
  classical
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  have hE := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
  have hm := (Finset.mem_product.mp hp).1
  refine Finset.mem_filter.mpr ⟨?_,(mem_blockSet f i _).mp (Q810.padRaised_left_in _ p)⟩
  rw [Q810.mem_mismatches] at hm ⊢
  simpa only [pad_free_connect f Q G hG i p hE,pad_free_connect f Q H hH i p hE] using hm

theorem pad_free_mismatch_eq (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : SameQuotient f Q H) (i : I) :
    ((Q810.mismatches (G.induce (blockSet f i : Set V)) (H.induce (blockSet f i : Set V)) ×ˢ
      (freeVertices f Q i).powerset).image (Q810.padRaised (blockSet f i))) =
      (Q810.mismatches G H).filter (fun q => f q.left = i) := by
  classical
  apply Finset.Subset.antisymm (pad_free_mismatch_subset f Q G H
    (sameQuotient_noCrossAdd f Q G hG) (sameQuotient_noCrossAdd f Q H hH) i)
  intro q hq
  obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hq
  have hr : f q.right = i := (mismatch_same_label f Q G H hG hH hm).symm.trans hl
  have hn := mismatch_no_neighbor f Q G H hG hH i hm hl
  obtain ⟨p,E,hE,rfl⟩ := Q810.padRaised_exists (blockSet f i) q
    ((mem_blockSet f i _).mpr hl) ((mem_blockSet f i _).mpr hr)
  have hE' : E ⊆ freeVertices f Q i := by
    intro z hz
    apply (mem_freeVertices f Q i z).mpr
    refine ⟨fun h => ((Q810.mem_opposite _ _).mp (hE hz)) ((mem_blockSet f i z).mpr h),?_⟩
    apply hn z
    change z ∈ (Q810.Query.raise (blockSet f i) p).kept ∪ E
    exact Finset.mem_union.mpr (Or.inr hz)
  refine Finset.mem_image.mpr ⟨(p,E),Finset.mem_product.mpr
    ⟨?_,Finset.mem_powerset.mpr hE'⟩,rfl⟩
  rw [Q810.mem_mismatches] at hm ⊢
  simpa only [pad_free_connect f Q G (sameQuotient_noCrossAdd f Q G hG) i (p,E) hE',
    pad_free_connect f Q H (sameQuotient_noCrossAdd f Q H hH) i (p,E) hE'] using hm

theorem pad_free_card (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V) (i : I) :
    ((Q810.mismatches (G.induce (blockSet f i : Set V)) (H.induce (blockSet f i : Set V)) ×ˢ
      (freeVertices f Q i).powerset).image (Q810.padRaised (blockSet f i))).card =
      2 ^ (Fintype.card V - (blockSet f i).card - weight f Q i) *
        Q810.distance (G.induce (blockSet f i : Set V)) (H.induce (blockSet f i : Set V)) := by
  classical
  rw [Finset.card_image_of_injOn (pad_free_injOn f Q i _),Finset.card_product,
    Finset.card_powerset,free_card f Q i]
  unfold Q810.distance
  exact Nat.mul_comm _ _

theorem mismatch_fiber_card (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : SameQuotient f Q H) (i : I) :
    ((Q810.mismatches G H).filter (fun q => f q.left = i)).card =
      2 ^ (Fintype.card V - (blockSet f i).card - weight f Q i) *
        Q810.distance (G.induce (blockSet f i : Set V)) (H.induce (blockSet f i : Set V)) := by
  rw [← pad_free_mismatch_eq f Q G H hG hH i,pad_free_card f Q G H i]

theorem weightedGoal (f : V → I) (Q : SimpleGraph I) : WeightedGoal f Q := by
  classical
  intro G H hG hH
  have hm : Set.MapsTo (fun q : Q810.Query V => f q.left)
      (Q810.mismatches G H : Set (Q810.Query V)) (Finset.univ : Finset I) :=
    fun _ _ => Finset.mem_univ _
  unfold Q810.distance weightedDistance
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro i _
  exact mismatch_fiber_card f Q G H hG hH i

theorem noCrossAddLowerGoal (f : V → I) (Q : SimpleGraph I) : NoCrossAddLowerGoal f Q := by
  classical
  intro G H hG hH i
  rw [← pad_free_card f Q G H i]
  exact Finset.card_le_card (fun q hq =>
    (Finset.mem_filter.mp (pad_free_mismatch_subset f Q G H
      (sameQuotient_noCrossAdd f Q G hG) hH i hq)).1)

end Q810.ModularChallenge
