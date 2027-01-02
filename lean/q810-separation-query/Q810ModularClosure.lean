import Q810ModularBarrier

namespace Q810.ModularChallenge
open SimpleGraph
open scoped BigOperators
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

theorem toggle_sameQuotient (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) (i : I) (u v : Q810.Part (blockSet f i)) :
    SameQuotient f Q (Q810.edgeToggle G u.val v.val) := by
  intro x y hne
  have hu := (mem_blockSet f i u.val).mp u.property
  have hv := (mem_blockSet f i v.val).mp v.property
  have hn : ¬ ((x=u.val ∧ y=v.val) ∨ (x=v.val ∧ y=u.val)) := by
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hne (hu.trans hv.symm)
    · exact hne (hv.trans hu.symm)
  exact (Q810.toggle_other G u.val v.val x y hn).trans (hG x y hne)

theorem toggle_other_block (f : V → I) (G : SimpleGraph V) (i j : I)
    (hij : j ≠ i) (u v : Q810.Part (blockSet f i)) :
    (Q810.edgeToggle G u.val v.val).induce (blockSet f j : Set V) =
      G.induce (blockSet f j : Set V) := by
  ext x y
  apply Q810.toggle_other
  have hx := (mem_blockSet f j x.val).mp x.property
  have hu := (mem_blockSet f i u.val).mp u.property
  have hv := (mem_blockSet f i v.val).mp v.property
  rintro (⟨he,_⟩ | ⟨he,_⟩)
  · exact hij (hx.symm.trans ((congrArg f he).trans hu))
  · exact hij (hx.symm.trans ((congrArg f he).trans hv))

theorem toggle_weighted_distance (f : V → I) (Q : SimpleGraph I) (G : SimpleGraph V)
    (hG : SameQuotient f Q G) (i : I) (u v : Q810.Part (blockSet f i)) :
    Q810.distance G (Q810.edgeToggle G u.val v.val) =
      2 ^ (Fintype.card V - (blockSet f i).card - weight f Q i) *
        Q810.distance (G.induce (blockSet f i : Set V))
          (Q810.edgeToggle (G.induce (blockSet f i : Set V)) u v) := by
  classical
  rw [weightedGoal f Q G _ hG (toggle_sameQuotient f Q G hG i u v),weightedDistance]
  rw [Finset.sum_eq_single i]
  · rw [Q810.toggle_induce]
  · intro j hj hji
    rw [toggle_other_block f G i j hji u v]
    have hz : Q810.mismatches (G.induce (blockSet f j : Set V))
        (G.induce (blockSet f j : Set V)) = ∅ := by
      ext q
      simp
    simp [Q810.distance,hz]
  · intro hi
    exact False.elim (hi (Finset.mem_univ _))

theorem enhancedCapGoal (f : V → I) (Q : SimpleGraph I) : EnhancedCapGoal f Q := by
  intro G i hG hB
  obtain ⟨u,v,huv,hle⟩ := hB
  refine ⟨u.val,v.val,(mem_blockSet f i _).mp u.property,(mem_blockSet f i _).mp v.property,
    Q810.child_ne_parent_ne (blockSet f i) huv,?_⟩
  rw [toggle_weighted_distance f Q G hG i u v]
  rw [Q810.part_card] at hle
  have ht := Q810.two_le_part_card (blockSet f i) u v huv
  have hcard := block_weight_le f Q i
  have he : (Fintype.card V - (blockSet f i).card - weight f Q i) +
      ((blockSet f i).card - 2) = Fintype.card V - 2 - weight f Q i := by
    omega
  calc
    _ ≤ 2 ^ (Fintype.card V - (blockSet f i).card - weight f Q i) *
        2 ^ ((blockSet f i).card - 2) := Nat.mul_le_mul_left _ hle
    _ = _ := by rw [← pow_add,he]

theorem child_cap_of_nontrivial (f : V → I) (G : SimpleGraph V) (i : I)
    (hG : childrenGood f G) (hn : 2 ≤ (blockSet f i).card) :
    Q810.B (G.induce (blockSet f i : Set V)) := by
  rcases (hG i).2 with hs | hb
  · have hc : Fintype.card (Q810.Part (blockSet f i)) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hs
    rw [Q810.part_card] at hc
    omega
  · exact hb

theorem noCrossAdd_equal_children_le (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : NoCrossAdd f Q H)
    (he : ∀ i : I, H.induce (blockSet f i : Set V) = G.induce (blockSet f i : Set V)) :
    H ≤ G := by
  intro x y ha
  by_cases hxy : f x = f y
  · have h1 : x ∈ blockSet f (f x) := (mem_blockSet f (f x) x).mpr rfl
    have h2 : y ∈ blockSet f (f x) := (mem_blockSet f (f x) y).mpr hxy.symm
    have h : (H.induce (blockSet f (f x) : Set V)).Adj ⟨x,h1⟩ ⟨y,h2⟩ := ha
    rw [he (f x)] at h
    exact h
  · exact (hG x y hxy).mpr (hH x y hxy ha)

theorem noCrossAdd_dominates (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (hH : NoCrossAdd f Q H)
    (hD : childrenGood f G) (hne : H ≠ G) :
    ∃ x y : V, x ≠ y ∧ Q810.distance G (Q810.edgeToggle G x y) ≤ Q810.distance G H := by
  classical
  by_cases hd : ∃ i : I, H.induce (blockSet f i : Set V) ≠ G.induce (blockSet f i : Set V)
  · obtain ⟨i,hi⟩ := hd
    obtain ⟨u,v,huv,hle⟩ := (hD i).1 _ hi
    refine ⟨u.val,v.val,Q810.child_ne_parent_ne (blockSet f i) huv,?_⟩
    rw [toggle_weighted_distance f Q G hG i u v]
    exact (Nat.mul_le_mul_left _ hle).trans (noCrossAddLowerGoal f Q G H hG hH i)
  · have he : ∀ i : I, H.induce (blockSet f i : Set V) = G.induce (blockSet f i : Set V) :=
      fun i => not_not.mp (fun h => hd ⟨i,h⟩)
    obtain ⟨u,v,ha,_,hle⟩ := Q810.deletion_lower (noCrossAdd_equal_children_le f Q G H hG hH he) hne
    refine ⟨u,v,ha.ne,?_⟩
    simpa [Q810.edgeToggle,ha] using hle

theorem goodGoal (f : V → I) (Q : SimpleGraph I) : GoodGoal f Q := by
  classical
  intro G _ hG hchildren hqual
  obtain ⟨k,hsize,hthreshold⟩ := hqual
  obtain ⟨x,y,_,_,hxy,hcap⟩ := enhancedCapGoal f Q G k hG
    (child_cap_of_nontrivial f G k hchildren hsize)
  have hB : Q810.B G := by
    refine ⟨x,y,hxy,hcap.trans ?_⟩
    have he : Fintype.card V - 2 - weight f Q k ≤ Fintype.card V - 2 := by omega
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) he
  refine ⟨?_,Or.inr hB⟩
  intro H hne
  by_cases hH : NoCrossAdd f Q H
  · exact noCrossAdd_dominates f Q G H hG hH hchildren hne
  · have hex : ∃ a b : V, f a ≠ f b ∧ ¬ Q.Adj (f a) (f b) ∧ H.Adj a b := by
      by_contra hn
      apply hH
      intro a b hab ha
      by_contra hq
      exact hn ⟨a,b,hab,hq,ha⟩
    obtain ⟨a,b,hab,hq,ha⟩ := hex
    have ht := hthreshold (f a) (f b) hab hq
    have he : Fintype.card V - 2 - weight f Q k ≤
        Fintype.card V - 2 - min (weight f Q (f a)) (weight f Q (f b)) := by omega
    refine ⟨x,y,hxy,hcap.trans ?_⟩
    exact (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) he).trans
      (crossAddLowerGoal f Q G H hG a b hab hq ha)

theorem allNontrivialGoal (f : V → I) (Q : SimpleGraph I) : AllNontrivialGoal f Q := by
  classical
  intro G hI hsur hG hchildren hsize
  letI : Nonempty I := hI
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset I) (weight f Q)
    Finset.univ_nonempty
  refine goodGoal f Q G hsur hG hchildren ⟨k,hsize k,?_⟩
  intro i j _ _
  exact (min_le_left _ _).trans (hk i (Finset.mem_univ _))

end Q810.ModularChallenge
