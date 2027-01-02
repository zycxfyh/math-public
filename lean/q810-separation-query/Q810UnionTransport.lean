import Q810UnionReach

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

def padRaised (A : Finset V) (p : Query (Part A) × Finset V) : Query V :=
  ⟨((Query.raise A p.1).left,(Query.raise A p.1).right,(Query.raise A p.1).kept ∪ p.2),
    (Query.raise A p.1).ordered,
    Finset.mem_union.mpr (Or.inl (Query.raise A p.1).left_mem),
    Finset.mem_union.mpr (Or.inl (Query.raise A p.1).right_mem)⟩

theorem padRaised_left_in (A : Finset V) (p : Query (Part A) × Finset V) :
    (padRaised A p).left ∈ A := p.1.left.property

theorem padRaised_right_in (A : Finset V) (p : Query (Part A) × Finset V) :
    (padRaised A p).right ∈ A := p.1.right.property

theorem padRaised_inside (A : Finset V) (p : Query (Part A) × Finset V)
    (h : p.2 ⊆ opposite A) :
    (padRaised A p).kept ∩ A = (Query.raise A p.1).kept := by
  change ((Query.raise A p.1).kept ∪ p.2) ∩ A = (Query.raise A p.1).kept
  ext w
  constructor
  · intro hw
    obtain ⟨hw',ha⟩ := Finset.mem_inter.mp hw
    exact (Finset.mem_union.mp hw').elim id
      (fun hw => False.elim (((mem_opposite A w).mp (h hw)) ha))
  · intro hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hw),
      Query.raise_subset A p.1 hw⟩

theorem padRaised_outside (A : Finset V) (p : Query (Part A) × Finset V)
    (h : p.2 ⊆ opposite A) : (padRaised A p).kept ∩ opposite A = p.2 := by
  change ((Query.raise A p.1).kept ∪ p.2) ∩ opposite A = p.2
  ext w
  constructor
  · intro hw
    obtain ⟨hw',ha⟩ := Finset.mem_inter.mp hw
    exact (Finset.mem_union.mp hw').elim
      (fun hw => False.elim (((mem_opposite A w).mp ha) (Query.raise_subset A p.1 hw))) id
  · intro hw
    exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hw),h hw⟩

theorem padRaised_connect (G : SimpleGraph V) (A : Finset V) (hG : NoCross G A)
    (p : Query (Part A) × Finset V) (h : p.2 ⊆ opposite A) :
    connected G (padRaised A p) ↔ connected (G.induce (A : Set V)) p.1 := by
  have he : retainIn A (padRaised A p) (padRaised_left_in A p) (padRaised_right_in A p) =
      Query.raise A p.1 :=
    Query.ext_data rfl rfl (padRaised_inside A p h)
  have hc := connected_noCross_retain G A hG (padRaised A p)
    (padRaised_left_in A p) (padRaised_right_in A p)
  rw [he] at hc
  exact hc.trans (connected_raise G A p.1).symm

theorem padRaised_injOn (A : Finset V) (s : Finset (Query (Part A))) :
    Set.InjOn (padRaised A) (↑(s ×ˢ (opposite A).powerset) : Set (Query (Part A) × Finset V)) := by
  intro p hp q hq he
  have hp' : p.2 ⊆ opposite A := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
  have hq' : q.2 ⊆ opposite A := Finset.mem_powerset.mp (Finset.mem_product.mp hq).2
  have ht := congrArg (fun x : Query V => x.kept ∩ A) he
  have hout := congrArg (fun x : Query V => x.kept ∩ opposite A) he
  have hl := congrArg (fun x : Query V => x.left) he
  have hr := congrArg (fun x : Query V => x.right) he
  have he' : Query.raise A p.1 = Query.raise A q.1 :=
    Query.ext_data hl hr
      ((padRaised_inside A p hp').symm.trans (ht.trans (padRaised_inside A q hq')))
  exact Prod.ext (Query.raise_injective A he')
    ((padRaised_outside A p hp').symm.trans (hout.trans (padRaised_outside A q hq')))

theorem padRaised_exists (A : Finset V) (q : Query V) (hl : q.left ∈ A) (hr : q.right ∈ A) :
    ∃ p : Query (Part A), ∃ E : Finset V, E ⊆ opposite A ∧ padRaised A (p,E) = q := by
  classical
  let q0 := retainIn A q hl hr
  have hs : q0.kept ⊆ A := fun _ h => (Finset.mem_inter.mp h).2
  obtain ⟨p,he⟩ := Query.raise_exists A q0 hs
  let E := q.kept ∩ opposite A
  have hE : E ⊆ opposite A := fun _ h => (Finset.mem_inter.mp h).2
  have ht : (padRaised A (p,E)).kept = q.kept := by
    change (Query.raise A p).kept ∪ E = q.kept
    rw [he]
    change (q.kept ∩ A) ∪ (q.kept ∩ opposite A) = q.kept
    ext w
    constructor
    · intro hw
      exact (Finset.mem_union.mp hw).elim
        (fun h => (Finset.mem_inter.mp h).1) (fun h => (Finset.mem_inter.mp h).1)
    · intro hw
      by_cases ha : w ∈ A
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hw,ha⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hw,(mem_opposite A w).mpr ha⟩))
  have hleft := congrArg (fun x : Query V => x.left) he
  have hright := congrArg (fun x : Query V => x.right) he
  exact ⟨p,E,hE,Query.ext_data hleft hright ht⟩

theorem mismatch_left_product (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hH : NoCross H A) :
    ((mismatches (G.induce (A : Set V)) (H.induce (A : Set V)) ×ˢ
        (opposite A).powerset).image (padRaised A)) =
      (mismatches G H).filter (fun q => q.left ∈ A) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have hE := Finset.mem_powerset.mp (Finset.mem_product.mp hp).2
    have hm := (Finset.mem_product.mp hp).1
    refine Finset.mem_filter.mpr ⟨?_,padRaised_left_in A p⟩
    rw [mem_mismatches] at hm ⊢
    simpa only [padRaised_connect G A hG p hE,padRaised_connect H A hH p hE] using hm
  · intro hq
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hq
    have hr := (mismatch_noCross_same G H A hG hH hm).mp hl
    obtain ⟨p,E,hE,rfl⟩ := padRaised_exists A q hl hr
    refine Finset.mem_image.mpr ⟨(p,E),Finset.mem_product.mpr ⟨?_,
      Finset.mem_powerset.mpr hE⟩,rfl⟩
    rw [mem_mismatches] at hm ⊢
    simpa only [padRaised_connect G A hG (p,E) hE,padRaised_connect H A hH (p,E) hE] using hm

theorem mismatch_left_count (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hH : NoCross H A) :
    ((mismatches G H).filter (fun q => q.left ∈ A)).card =
      distance (G.induce (A : Set V)) (H.induce (A : Set V)) * 2 ^ (opposite A).card := by
  classical
  calc
    _ = ((mismatches (G.induce (A : Set V)) (H.induce (A : Set V)) ×ˢ
        (opposite A).powerset).image (padRaised A)).card :=
      congrArg Finset.card (mismatch_left_product G H A hG hH).symm
    _ = (mismatches (G.induce (A : Set V)) (H.induce (A : Set V)) ×ˢ
        (opposite A).powerset).card := Finset.card_image_of_injOn (padRaised_injOn A _)
    _ = _ := by rw [Finset.card_product,Finset.card_powerset] <;> rfl

@[simp] theorem opposite_opposite (A : Finset V) : opposite (opposite A) = A := by
  classical
  ext w
  simp

theorem union_distance_exact (G H : SimpleGraph V) (A : Finset V)
    (hG : NoCross G A) (hH : NoCross H A) :
    distance G H =
      distance (G.induce (A : Set V)) (H.induce (A : Set V)) * 2 ^ (opposite A).card +
      distance (G.induce (opposite A : Set V)) (H.induce (opposite A : Set V)) * 2 ^ A.card := by
  classical
  have hfilter : (mismatches G H).filter (fun q => q.left ∉ A) =
      (mismatches G H).filter (fun q => q.left ∈ opposite A) := by
    ext q
    simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := mismatches G H)
    (fun q => q.left ∈ A)
  change (mismatches G H).card = _
  rw [← hsplit,hfilter,mismatch_left_count G H A hG hH,
    mismatch_left_count G H (opposite A) (noCross_opposite G A hG) (noCross_opposite H A hH),
    opposite_opposite]

end Q810
