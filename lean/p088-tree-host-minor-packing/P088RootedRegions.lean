import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

namespace P088

/-- Abstract rooted-subtree packing/transversal lemma.
    The order has linearly ordered predecessors, a strictly increasing height,
    and each region contains its top and the intervals from its top.
    This is not yet an adapter to SimpleGraph.IsTree or tree decompositions. -/
theorem rooted_region_packing {V I : Type*} [PartialOrder V] [DecidableEq I]
    (S : I → Set V) (top : I → V) (height : V → ℕ)
    (hheight : StrictMono height)
    (hchain : ∀ {x a b : V}, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (hmem : ∀ i, top i ∈ S i)
    (hleast : ∀ i x, x ∈ S i → top i ≤ x)
    (hinterval : ∀ i x y, y ∈ S i → top i ≤ x → x ≤ y → x ∈ S i)
    (F : Finset I) :
    ∃ P : Finset I, P ⊆ F ∧
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ j ∈ F, ∃ i ∈ P, top i ∈ S j := by
  classical
  refine Finset.strongInductionOn F ?_
  intro F ih
  by_cases hF : F.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image F (height ∘ top) hF
    let R := F.filter (fun j => top i ∉ S j)
    have hsub : R ⊆ F := Finset.filter_subset _ _
    have hnot : i ∉ R := by simp [R,hmem]
    have hRlt : R ⊂ F := lt_of_le_of_ne hsub (fun he => hnot (he.symm ▸ hi))
    obtain ⟨P,hP,hpair,hhit⟩ := ih R hRlt
    have hdis : ∀ j ∈ R, Disjoint (S i) (S j) := by
      intro j hj
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      have hix := hleast i x hxi
      have hjx := hleast j x hxj
      have hjle : top j ≤ top i := by
        rcases hchain hix hjx with h | h
        · by_contra hn
          have hlt : top i < top j := lt_of_le_not_ge h hn
          exact (not_lt_of_ge (hmax j (hsub hj))) (hheight hlt)
        · exact h
      exact (Finset.mem_filter.mp hj).2 (hinterval j (top i) x hxj hjle hix)
    refine ⟨insert i P, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hsub (hP hj)
    · intro j hj k hk hne
      rcases Finset.mem_insert.mp hj with hj_eq | hjP
      · subst j
        rcases Finset.mem_insert.mp hk with hk_eq | hkP
        · subst k
          exact False.elim (hne rfl)
        · exact hdis k (hP hkP)
      · rcases Finset.mem_insert.mp hk with hk_eq | hkP
        · subst k
          exact (hdis j (hP hjP)).symm
        · exact hpair j hjP k hkP hne
    · intro j hj
      by_cases ht : top i ∈ S j
      · exact ⟨i,Finset.mem_insert_self _ _,ht⟩
      · obtain ⟨k,hk,hkt⟩ := hhit j (Finset.mem_filter.mpr ⟨hj,ht⟩)
        exact ⟨k,Finset.mem_insert_of_mem hk,hkt⟩
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    subst F
    exact ⟨∅, by simp, by simp, by simp⟩

/-- If no k pairwise disjoint regions exist then at most k-1 tops hit each
    member. This finite bound is independent of the vertices of the host. -/
theorem rooted_region_transversal {V I : Type*} [PartialOrder V]
    [DecidableEq I] [DecidableEq V]
    (S : I → Set V) (top : I → V) (height : V → ℕ)
    (hheight : StrictMono height)
    (hchain : ∀ {x a b : V}, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (hmem : ∀ i, top i ∈ S i)
    (hleast : ∀ i x, x ∈ S i → top i ≤ x)
    (hinterval : ∀ i x y, y ∈ S i → top i ≤ x → x ≤ y → x ∈ S i)
    (F : Finset I) (k : ℕ)
    (hn : ∀ P : Finset I, P ⊆ F →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (S i) (S j)) → P.card < k) :
    ∃ X : Finset V, X.card < k ∧ ∀ j ∈ F, ∃ x ∈ X, x ∈ S j := by
  obtain ⟨P,hP,hpair,hhit⟩ :=
    rooted_region_packing S top height hheight hchain hmem hleast hinterval F
  refine ⟨P.image top, lt_of_le_of_lt Finset.card_image_le (hn P hP hpair), ?_⟩
  intro j hj
  obtain ⟨i,hi,hit⟩ := hhit j hj
  exact ⟨top i, Finset.mem_image.mpr ⟨i,hi,rfl⟩,hit⟩

end P088
