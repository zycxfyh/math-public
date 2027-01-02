import Q810ModularTransport

namespace Q810.ModularChallenge
open SimpleGraph
universe u v
variable {V : Type u} [LinearOrder V] [Fintype V]
variable {I : Type v} [DecidableEq I] [Fintype I]

theorem cross_add_bound_ordered (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (i : I) (a b : V) (hab : a < b)
    (hlabel : f a ≠ f b) (hside : f a = i ∨ f b = i)
    (ha : ¬ Q.Adj i (f a)) (hb : ¬ Q.Adj i (f b)) (hH : H.Adj a b) :
    2 ^ (Fintype.card V - 2 - weight f Q i) ≤ Q810.distance G H := by
  classical
  let allowed := (Finset.univ : Finset V) \ neighboringVertices f Q i
  let rest := (allowed.erase a).erase b
  let g := Q810.Query.endpoints a b hab
  have haa : a ∈ allowed := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun h => ha ((mem_neighboringVertices f Q i a).mp h)⟩
  have hbb : b ∈ allowed.erase a := Finset.mem_erase.mpr
    ⟨hab.ne.symm,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hb ((mem_neighboringVertices f Q i b).mp h)⟩⟩
  have hi : Set.InjOn g (rest.powerset : Set (Finset V)) := by
    intro X hx Y hy he
    have hx' : X ⊆ rest := Finset.mem_powerset.mp hx
    have hy' : Y ⊆ rest := Finset.mem_powerset.mp hy
    have hr : insert a (insert b X) = insert a (insert b Y) :=
      congrArg Q810.Query.kept he
    have disjointAB : ∀ {T : Finset V}, T ⊆ rest → ∀ w ∈ T, w ≠ a ∧ w ≠ b := by
      intro T hT w hw
      have hmem := Finset.mem_erase.mp (hT hw)
      exact ⟨(Finset.mem_erase.mp hmem.2).1,hmem.1⟩
    ext w
    constructor
    · intro hw
      obtain ⟨h1,h2⟩ := disjointAB hx' w hw
      have hm : w ∈ insert a (insert b X) :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hw)))
      rw [hr] at hm
      simpa only [Finset.mem_insert,h1,h2,false_or] using hm
    · intro hw
      obtain ⟨h1,h2⟩ := disjointAB hy' w hw
      have hm : w ∈ insert a (insert b Y) :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hw)))
      rw [← hr] at hm
      simpa only [Finset.mem_insert,h1,h2,false_or] using hm
  have hs : rest.powerset.image g ⊆ Q810.mismatches G H := by
    intro q hq
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hq
    have hT' : T ⊆ rest := Finset.mem_powerset.mp hT
    have hn : ∀ z ∈ (g T).kept, ¬ Q.Adj i (f z) := by
      intro z hz
      change z ∈ insert a (insert b T) at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb
      have hm : z ∈ allowed := (Finset.mem_erase.mp (Finset.mem_erase.mp (hT' hz)).2).2
      exact fun h => (Finset.mem_sdiff.mp hm).2 ((mem_neighboringVertices f Q i z).mpr h)
    have hG' : ¬ Q810.connected G (g T) := by
      intro hr
      have he := retained_reachable_same f Q G (sameQuotient_noCrossAdd f Q G hG)
        i (g T).kept hn hr
      change f a = i ↔ f b = i at he
      rcases hside with hl | hr
      · exact hlabel (hl.trans (he.mp hl).symm)
      · exact hlabel ((he.mpr hr).trans hr.symm)
    apply (Q810.mem_mismatches G H (g T)).mpr
    intro he
    exact hG' (he.mpr (Q810.adjacent_connected H (g T) hH))
  have hcard : rest.card = Fintype.card V - 2 - weight f Q i := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hbb,Finset.card_erase_of_mem haa]
    have hallow : allowed.card = Fintype.card V - weight f Q i := by
      unfold allowed weight
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  calc
    2 ^ (Fintype.card V - 2 - weight f Q i) = rest.powerset.card := by
      rw [Finset.card_powerset,hcard]
    _ = (rest.powerset.image g).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ Q810.distance G H := Finset.card_le_card hs

theorem cross_add_bound_side (f : V → I) (Q : SimpleGraph I) (G H : SimpleGraph V)
    (hG : SameQuotient f Q G) (x y : V) (hne : f x ≠ f y)
    (hn : ¬ Q.Adj (f x) (f y)) (hH : H.Adj x y) :
    2 ^ (Fintype.card V - 2 - weight f Q (f x)) ≤ Q810.distance G H := by
  have hxy : x ≠ y := fun h => hne (congrArg f h)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact cross_add_bound_ordered f Q G H hG (f x) x y h hne (Or.inl rfl)
      (fun h => h.ne rfl) hn hH
  · exact cross_add_bound_ordered f Q G H hG (f x) y x h hne.symm (Or.inr rfl)
      hn (fun h => h.ne rfl) hH.symm

theorem crossAddLowerGoal (f : V → I) (Q : SimpleGraph I) : CrossAddLowerGoal f Q := by
  intro G H hG x y hne hn hH
  rcases le_total (weight f Q (f x)) (weight f Q (f y)) with h | h
  · rw [min_eq_left h]
    exact cross_add_bound_side f Q G H hG x y hne hn hH
  · rw [min_eq_right h]
    exact cross_add_bound_side f Q G H hG y x hne.symm (fun ha => hn ha.symm) hH.symm

end Q810.ModularChallenge
